import OMAStatements.S_oeis_a347171
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Proof of OEIS A347171: Exact Real Root Count of the Golay-Rudin-Shapiro Polynomials P_n

We prove `OMA.S_oeis_a347171.main`: for every natural number `n`, the number of distinct real roots
of `P n` equals `A285869 n`.

## Outline

1. **Exact two-term recurrence.** Splitting `0 <= j < 2^(n+1)` into even and odd indices `2j` and
   `2j + 1` yields the coupled system `p (n+1) y = p n y + y * q n y` and
   `q (n+1) y = p n y - y * q n y`, where `p n y = (P n).eval y`. Eliminating `q` gives
   `p (n+2) y = (1 - y) * p (n+1) y + 2 * y * p n y` with `p 0 y = 1` and `p 1 y = 1 + y`.
   In particular `p n 0 = 1`, so `P n != 0` for every `n`.

2. **Hyperbolic regimes (`y^2 + 6y + 1 >= 0`).**
   - On `(-inf, -3 - 2*sqrt 2]` and `[-3 + 2*sqrt 2, 0]`, the characteristic roots are real and
     positive (or equal), and explicit sign comparisons show `p n y != 0` for all `n`.
   - On `(0, inf)`, the characteristic roots satisfy `rp > 0 > rm` with `A > 0 > B`. For odd `n`,
     `p n y > 0` everywhere; for even `n >= 2`, the ratio `(-B/A) * (-rm/rp)^n` is strictly
     increasing on `(0, inf)`, while `p n 0 = 1 > 0` and `p n 4 < 0`, yielding a unique positive
     root.

3. **Oscillatory regime (`-3 - 2*sqrt 2 < y < -3 + 2*sqrt 2`).**
   Substituting `y = -u^2` with `u in (sqrt 2 - 1, sqrt 2 + 1)` gives the exact trigonometric
   formula `p n (-u^2) * sin (theta u) = (sqrt 2 * u)^n * u * sin (n * theta u + alpha u)`, where
   `theta u = arccos ((1 + u^2) / (2 * sqrt 2 * u))` and
   `alpha u = arccos ((1 - 3 * u^2) / (2 * sqrt 2 * u^2))`.
   The phase `f n u = n * theta u + alpha u` has derivative
   `(n * (1 - u^2) + 2) / (u * sqrt (6 * u^2 - u^4 - 1))`, so for `n >= 1` it is strictly
   increasing on `[sqrt 2 - 1, u_star n]` from `0` to `M_n` and strictly decreasing on
   `[u_star n, sqrt 2 + 1]` from `M_n` to `pi`, where `u_star n = sqrt (1 + 2 / n)`.
   Since `(n + 3) * pi / 4 = f n 1 < M_n < (n + 4) * pi / 4`, setting `K = (n + 3) / 4` gives
   `K * pi < M_n < (K + 1) * pi`. Thus `f n` hits `K` multiples of `pi` on `(sqrt 2 - 1, u_star n)`
   and `K - 1` multiples of `pi` on `(u_star n, sqrt 2 + 1)`, for a total of `2 * K - 1` roots in
   `(-3 - 2 * sqrt 2, -3 + 2 * sqrt 2)`.

4. **Summing the disjoint regions** yields `(2 * K - 1) + (if n % 2 = 0 then 1 else 0) = A285869 n`
   for all `n >= 1`, and `0 = A285869 0` for `n = 0`.
-/

namespace OMA.A347171Proof

open OMA.S_oeis_a347171 Polynomial Real

/-! ### Section 1: Bit identities and the 2-term recurrence -/

private lemma r_eq_filter_card {j N : ℕ} (hN : j ≤ N) :
    r j = ((Finset.range N).filter fun i =>
      j.testBit i = true ∧ j.testBit (i + 1) = true).card := by
  unfold r
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hi, hi1⟩
    refine ⟨?_, hi, hi1⟩
    by_contra h
    push Not at h
    have hjlt : j < 2 ^ i := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (le_trans hN h))
    rw [Nat.testBit_lt_two_pow hjlt] at hi
    exact Bool.false_ne_true hi
  · rintro ⟨_, hi, hi1⟩
    refine ⟨?_, hi, hi1⟩
    by_contra h
    push Not at h
    have hjlt : j < 2 ^ i := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hjlt] at hi
    exact Bool.false_ne_true hi

private lemma testBit_two_mul_zero (j : ℕ) : (2 * j).testBit 0 = false := by
  simp [Nat.testBit_zero]

private lemma testBit_two_mul_succ (j i : ℕ) : (2 * j).testBit (i + 1) = j.testBit i := by
  rw [Nat.testBit_succ]
  simp

private lemma testBit_two_mul_add_one_zero (j : ℕ) : (2 * j + 1).testBit 0 = true := by
  simp [Nat.testBit_zero]

private lemma testBit_two_mul_add_one_succ (j i : ℕ) :
    (2 * j + 1).testBit (i + 1) = j.testBit i := by
  rw [Nat.testBit_succ]
  have : (2 * j + 1) / 2 = j := by omega
  rw [this]

private lemma r_two_mul (j : ℕ) : r (2 * j) = r j := by
  rw [r_eq_filter_card (N := 2 * j + 1) (by omega)]
  rw [r_eq_filter_card (N := 2 * j) (by omega)]
  apply Finset.card_bij (fun i _ => i - 1)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    rcases hi with ⟨hlt, h1, h2⟩
    cases i with
    | zero =>
      rw [testBit_two_mul_zero] at h1
      exact absurd h1 Bool.false_ne_true
    | succ k =>
      simp only [Nat.add_sub_cancel]
      rw [testBit_two_mul_succ] at h1 h2
      exact ⟨by omega, h1, h2⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter] at hi₁ hi₂
    cases i₁ with
    | zero =>
      rw [testBit_two_mul_zero] at hi₁
      exact absurd hi₁.2.1 Bool.false_ne_true
    | succ k₁ =>
      cases i₂ with
      | zero =>
        rw [testBit_two_mul_zero] at hi₂
        exact absurd hi₂.2.1 Bool.false_ne_true
      | succ k₂ =>
        simp only [Nat.add_sub_cancel] at heq
        omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨k + 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [testBit_two_mul_succ, testBit_two_mul_succ]
    exact ⟨by omega, hk.2.1, hk.2.2⟩

private lemma r_two_mul_add_one (j : ℕ) :
    r (2 * j + 1) = r j + if j.testBit 0 = true then 1 else 0 := by
  rw [r_eq_filter_card (N := 2 * j + 2) (by omega)]
  rw [r_eq_filter_card (N := 2 * j + 1) (by omega)]
  set S := (Finset.range (2 * j + 2)).filter fun i =>
    (2 * j + 1).testBit i = true ∧ (2 * j + 1).testBit (i + 1) = true
  have hsplit : S = (S.filter (· = 0)) ∪ (S.filter (· ≠ 0)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint (S.filter (· = 0)) (S.filter (· ≠ 0)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    exact hx2.2 hx1.2
  rw [hsplit, Finset.card_union_of_disjoint hdisj, add_comm]
  congr 1
  · apply Finset.card_bij (fun i _ => i - 1)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, S] at hi ⊢
      rcases hi with ⟨⟨hlt, h1, h2⟩, hne⟩
      cases i with
      | zero => exact absurd rfl hne
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [testBit_two_mul_add_one_succ] at h1 h2
        exact ⟨by omega, h1, h2⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter] at hi₁ hi₂
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨k + 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range, S, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, not_false_eq_true, and_true]
      rw [testBit_two_mul_add_one_succ, testBit_two_mul_add_one_succ]
      exact ⟨by omega, hk.2.1, hk.2.2⟩
  · by_cases hj : j.testBit 0 = true
    · rw [if_pos hj]
      have h0 : S.filter (· = 0) = {0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_range, S]
        constructor
        · intro hx; exact hx.2
        · rintro rfl
          refine ⟨⟨by omega, testBit_two_mul_add_one_zero j, ?_⟩, rfl⟩
          rw [show (0 : ℕ) + 1 = 0 + 1 from rfl, testBit_two_mul_add_one_succ]
          exact hj
      rw [h0, Finset.card_singleton]
    · rw [if_neg hj]
      have h0 : S.filter (· = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, S, Finset.mem_range]
        rintro ⟨⟨_, _, h2⟩, rfl⟩
        rw [testBit_two_mul_add_one_succ] at h2
        exact hj h2
      rw [h0, Finset.card_empty]

private lemma grs_two_mul (j : ℕ) : grs (2 * j) = grs j := by
  simp [grs, r_two_mul]

private lemma grs_two_mul_add_one (j : ℕ) :
    grs (2 * j + 1) = if j.testBit 0 = true then -grs j else grs j := by
  unfold grs
  rw [r_two_mul_add_one]
  split_ifs <;> simp [pow_succ]

private lemma wt_two_mul (j : ℕ) : wt (2 * j) = wt j := by
  unfold wt
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [Nat.digits_def' (by omega : 1 < 2) (by omega : 0 < 2 * j)]
    simp

private lemma wt_two_mul_add_one (j : ℕ) : wt (2 * j + 1) = wt j + 1 := by
  unfold wt
  rw [Nat.digits_def' (by omega : 1 < 2) (by omega : 0 < 2 * j + 1)]
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  rw [h1, h2]
  simp [add_comm]

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) (F : ℕ → α) :
    ∑ j ∈ Finset.range (2 * m), F j = ∑ j ∈ Finset.range m, (F (2 * j) + F (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private noncomputable def p (n : ℕ) (y : ℝ) : ℝ := (P n).eval y

private noncomputable def q (n : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), (if j.testBit 0 = true then -(grs j : ℝ) else (grs j : ℝ)) * y ^ wt j

private lemma p_eq_sum (n : ℕ) (y : ℝ) :
    p n y = ∑ j ∈ Finset.range (2 ^ n), (grs j : ℝ) * y ^ wt j := by
  unfold p P
  simp [Polynomial.eval_finsetSum]

private lemma p_zero (y : ℝ) : p 0 y = 1 := by
  simp [p_eq_sum, grs, r, wt]

private lemma p_one (y : ℝ) : p 1 y = 1 + y := by
  rw [p_eq_sum]
  have h2 : (2 : ℕ) ^ 1 = 2 := by norm_num
  rw [h2, Finset.sum_range_succ, Finset.sum_range_one]
  have hr0 : r 0 = 0 := by decide
  have hr1 : r 1 = 0 := by decide
  have hw0 : wt 0 = 0 := by decide
  have hw1 : wt 1 = 1 := by decide
  simp [grs, hr0, hr1, hw0, hw1]

private lemma p_succ (n : ℕ) (y : ℝ) : p (n + 1) y = p n y + y * q n y := by
  rw [p_eq_sum, show 2 ^ (n + 1) = 2 * 2 ^ n by ring, sum_range_two_mul, Finset.sum_add_distrib]
  rw [p_eq_sum, q, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [grs_two_mul, wt_two_mul]
  · apply Finset.sum_congr rfl
    intro j _
    rw [grs_two_mul_add_one, wt_two_mul_add_one, pow_succ]
    split_ifs <;> push_cast <;> ring

private lemma q_succ (n : ℕ) (y : ℝ) : q (n + 1) y = p n y - y * q n y := by
  unfold q
  rw [show 2 ^ (n + 1) = 2 * 2 ^ n by ring, sum_range_two_mul, Finset.sum_add_distrib]
  rw [p_eq_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [testBit_two_mul_zero]
    simp [grs_two_mul, wt_two_mul]
  · apply Finset.sum_congr rfl
    intro j _
    rw [testBit_two_mul_add_one_zero]
    simp only [↓reduceIte, grs_two_mul_add_one, wt_two_mul_add_one, pow_succ]
    split_ifs <;> push_cast <;> ring

private lemma p_rec (n : ℕ) (y : ℝ) :
    p (n + 2) y = (1 - y) * p (n + 1) y + 2 * y * p n y := by
  have h1 := p_succ n y
  have h2 : p (n + 2) y = p (n + 1) y + y * q (n + 1) y := p_succ (n + 1) y
  have h3 := q_succ n y
  rw [h2, h3]
  linear_combination y * h1

private lemma p_eval_zero (n : ℕ) : p n 0 = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact p_zero 0
    | 1 => simp [p_one]
    | m + 2 =>
      rw [p_rec, ih (m + 1) (by omega), ih m (by omega)]
      ring

private lemma P_ne_zero (n : ℕ) : P n ≠ 0 := by
  intro h
  have h0 := p_eval_zero n
  unfold p at h0
  rw [h, Polynomial.eval_zero] at h0
  norm_num at h0

private lemma mem_roots_toFinset_iff (n : ℕ) (y : ℝ) :
    y ∈ (P n).roots.toFinset ↔ p n y = 0 := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (P_ne_zero n), Polynomial.IsRoot.def]
  rfl

/-! ### Section 2: Closed form in the hyperbolic regimes (`y^2 + 6*y + 1 >= 0`) -/

private lemma p_closed_form_pos_disc (n : ℕ) {y : ℝ} (hD : 0 < y ^ 2 + 6 * y + 1) :
    let D := Real.sqrt (y ^ 2 + 6 * y + 1)
    let rp := (1 - y + D) / 2
    let rm := (1 - y - D) / 2
    let A := (1 + 3 * y + D) / (2 * D)
    let B := (-1 - 3 * y + D) / (2 * D)
    p n y = A * rp ^ n + B * rm ^ n := by
  intro D rp rm A B
  have hDpos : 0 < D := Real.sqrt_pos.mpr hD
  have hDsq : D ^ 2 = y ^ 2 + 6 * y + 1 := Real.sq_sqrt hD.le
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hrp : rp ^ 2 = (1 - y) * rp + 2 * y := by
    dsimp [rp]; nlinarith
  have hrm : rm ^ 2 = (1 - y) * rm + 2 * y := by
    dsimp [rm]; nlinarith
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      rw [p_zero]
      dsimp [A, B]
      field_simp
      ring
    | 1 =>
      rw [p_one]
      dsimp [A, B, rp, rm]
      field_simp
      nlinarith
    | m + 2 =>
      rw [p_rec, ih (m + 1) (by omega), ih m (by omega)]
      have h1 : rp ^ (m + 2) = rp ^ 2 * rp ^ m := by ring
      have h2 : rm ^ (m + 2) = rm ^ 2 * rm ^ m := by ring
      have h3 : rp ^ (m + 1) = rp * rp ^ m := by ring
      have h4 : rm ^ (m + 1) = rm * rm ^ m := by ring
      rw [h1, h2, h3, h4, hrp, hrm]
      ring

private lemma p_closed_form_zero_disc (n : ℕ) {y : ℝ} (hD : y ^ 2 + 6 * y + 1 = 0) :
    2 * ((1 - y) / 2) * p n y = ((1 - y) / 2) ^ n * ((1 - y) + (n : ℝ) * (1 + 3 * y)) := by
  set r0 := (1 - y) / 2
  have hr0_eq : 1 - y = 2 * r0 := by dsimp [r0]; ring
  have h2y : 2 * y = -r0 ^ 2 := by dsimp [r0]; nlinarith
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      rw [p_zero]; dsimp [r0]; simp; ring
    | 1 =>
      rw [p_one]; dsimp [r0]; simp; ring
    | m + 2 =>
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      rw [p_rec]
      have hstep : 2 * r0 * ((1 - y) * p (m + 1) y + 2 * y * p m y) =
          (1 - y) * (2 * r0 * p (m + 1) y) + 2 * y * (2 * r0 * p m y) := by ring
      rw [hstep, ih1, ih0, hr0_eq, h2y]
      push_cast
      ring

private lemma p_ne_zero_of_neg_disc_nonneg (n : ℕ) {y : ℝ} (hy : y < 0)
    (hD : 0 ≤ y ^ 2 + 6 * y + 1) : p n y ≠ 0 := by
  rcases eq_or_lt_of_le hD with hDeq | hDpos
  · have hform := p_closed_form_zero_disc n hDeq.symm
    intro hp0
    rw [hp0, mul_zero] at hform
    have hr0pos : 0 < (1 - y) / 2 := by linarith
    have hr0pow : ((1 - y) / 2) ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hr0pos)
    have hlin : (1 - y) + (n : ℝ) * (1 + 3 * y) = 0 := by
      rcases mul_eq_zero.mp hform.symm with h | h
      · exact absurd h hr0pow
      · exact h
    by_cases h3 : 0 < 1 + 3 * y
    · have h1y : 0 < 1 - y := by linarith
      have : 0 < (1 - y) + (n : ℝ) * (1 + 3 * y) := by positivity
      linarith
    · push Not at h3
      have hy5 : y < -5 := by
        by_contra hge
        push Not at hge
        nlinarith
      cases n with
      | zero => simp at hlin; linarith
      | succ m =>
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
  · have hform := p_closed_form_pos_disc n hDpos
    set D := Real.sqrt (y ^ 2 + 6 * y + 1)
    have hDpos' : 0 < D := Real.sqrt_pos.mpr hDpos
    have hDsq : D ^ 2 = y ^ 2 + 6 * y + 1 := Real.sq_sqrt hDpos.le
    set rp := (1 - y + D) / 2
    set rm := (1 - y - D) / 2
    set A := (1 + 3 * y + D) / (2 * D)
    set B := (-1 - 3 * y + D) / (2 * D)
    change p n y = A * rp ^ n + B * rm ^ n at hform
    have hrm_pos : 0 < rm := by
      dsimp [rm]
      have : D < 1 - y := by nlinarith
      linarith
    have hrp_gt : rm < rp := by dsimp [rp, rm]; linarith
    have hAB : A + B = 1 := by
      dsimp [A, B]; field_simp; ring
    by_cases h3 : 0 < 1 + 3 * y
    · have hDlt : D < 1 + 3 * y := by nlinarith
      have hApos : 0 < A := by dsimp [A]; positivity
      have hBneg : B < 0 := by
        dsimp [B]
        exact div_neg_of_neg_of_pos (by linarith) (by linarith)
      have hAgt : -B < A := by linarith
      have hrpow : rm ^ n ≤ rp ^ n := pow_le_pow_left₀ hrm_pos.le hrp_gt.le n
      have hval : 0 < A * rp ^ n + B * rm ^ n := by
        have hrm_pow_pos : 0 < rm ^ n := pow_pos hrm_pos n
        nlinarith
      rw [hform]; exact ne_of_gt hval
    · push Not at h3
      have hy5 : y < -5 := by
        by_contra hge
        push Not at hge
        nlinarith
      have hDlt : D < -(1 + 3 * y) := by nlinarith
      have hAneg : A < 0 := by
        dsimp [A]
        exact div_neg_of_neg_of_pos (by linarith) (by linarith)
      have hBpos : 0 < B := by
        dsimp [B]
        exact div_pos (by linarith) (by linarith)
      cases n with
      | zero => rw [p_zero]; norm_num
      | succ m =>
        have hp1 : A * rp + B * rm = 1 + y := by
          have := p_closed_form_pos_disc 1 hDpos
          rw [p_one] at this
          simpa [D, rp, rm, A, B] using this.symm
        have h1y : 1 + y < 0 := by linarith
        have hstep : B * rm < (-A) * rp := by linarith
        have hrpow : rm ^ m ≤ rp ^ m := pow_le_pow_left₀ hrm_pos.le hrp_gt.le m
        have hrm_pow_pos : 0 < rm ^ m := pow_pos hrm_pos m
        have hArp_pos : 0 < (-A) * rp := mul_pos (by linarith) (lt_trans hrm_pos hrp_gt)
        have hval : A * rp ^ (m + 1) + B * rm ^ (m + 1) < 0 := by
          rw [pow_succ', pow_succ']
          have h1 : (-A) * rp * rm ^ m ≤ (-A) * rp * rp ^ m :=
            mul_le_mul_of_nonneg_left hrpow hArp_pos.le
          have h2 : B * rm * rm ^ m < (-A) * rp * rm ^ m :=
            mul_lt_mul_of_pos_right hstep hrm_pow_pos
          linarith
        rw [hform]; exact ne_of_lt hval

/-! ### Section 3: Positive roots (`y > 0`) -/

private lemma p_pos_of_pos_odd {n : ℕ} (hodd : n % 2 = 1) {y : ℝ} (hy : 0 < y) :
    0 < p n y := by
  have hD : 0 < y ^ 2 + 6 * y + 1 := by nlinarith
  have hform := p_closed_form_pos_disc n hD
  set D := Real.sqrt (y ^ 2 + 6 * y + 1)
  have hDpos : 0 < D := Real.sqrt_pos.mpr hD
  have hDsq : D ^ 2 = y ^ 2 + 6 * y + 1 := Real.sq_sqrt hD.le
  set rp := (1 - y + D) / 2
  set rm := (1 - y - D) / 2
  set A := (1 + 3 * y + D) / (2 * D)
  set B := (-1 - 3 * y + D) / (2 * D)
  have hDgt1 : |1 - y| < D := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hrp_pos : 0 < rp := by
    dsimp [rp]; linarith [(abs_lt.mp hDgt1).1, (abs_lt.mp hDgt1).2]
  have hrm_neg : rm < 0 := by
    dsimp [rm]; linarith [(abs_lt.mp hDgt1).1, (abs_lt.mp hDgt1).2]
  have hDlt3 : D < 1 + 3 * y := by nlinarith
  have hApos : 0 < A := by dsimp [A]; positivity
  have hBneg : B < 0 := by
    dsimp [B]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hrm_pow_neg : rm ^ n < 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [pow_succ, pow_mul]
    have hsq : 0 < rm ^ 2 := sq_pos_of_neg hrm_neg
    have hpow : 0 < (rm ^ 2) ^ k := pow_pos hsq k
    nlinarith
  rw [hform]
  have h1 : 0 < A * rp ^ n := mul_pos hApos (pow_pos hrp_pos n)
  have h2 : 0 < B * rm ^ n := mul_pos_of_neg_of_neg hBneg hrm_pow_neg
  linarith

private lemma strictMono_sqrt_add_id :
    StrictMono (fun t : ℝ => Real.sqrt (t ^ 2 + 8) + t) := by
  intro t₁ t₂ hlt
  have h1 : 0 < Real.sqrt (t₁ ^ 2 + 8) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sqrt (t₂ ^ 2 + 8) := Real.sqrt_pos.mpr (by positivity)
  have hsq1 : Real.sqrt (t₁ ^ 2 + 8) ^ 2 = t₁ ^ 2 + 8 := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (t₂ ^ 2 + 8) ^ 2 = t₂ ^ 2 + 8 := Real.sq_sqrt (by positivity)
  have hdiff : (Real.sqrt (t₁ ^ 2 + 8) - Real.sqrt (t₂ ^ 2 + 8)) *
      (Real.sqrt (t₁ ^ 2 + 8) + Real.sqrt (t₂ ^ 2 + 8)) = (t₁ - t₂) * (t₁ + t₂) := by
    nlinarith
  have hbound1 : |t₁| < Real.sqrt (t₁ ^ 2 + 8) := by
    rw [abs_lt]; constructor <;> nlinarith
  have hbound2 : |t₂| < Real.sqrt (t₂ ^ 2 + 8) := by
    rw [abs_lt]; constructor <;> nlinarith
  have hsum_lt : -(Real.sqrt (t₁ ^ 2 + 8) + Real.sqrt (t₂ ^ 2 + 8)) < t₁ + t₂ ∧
      t₁ + t₂ < Real.sqrt (t₁ ^ 2 + 8) + Real.sqrt (t₂ ^ 2 + 8) := by
    constructor <;> linarith [(abs_lt.mp hbound1).1, (abs_lt.mp hbound1).2,
      (abs_lt.mp hbound2).1, (abs_lt.mp hbound2).2]
  have hden : 0 < Real.sqrt (t₁ ^ 2 + 8) + Real.sqrt (t₂ ^ 2 + 8) := by linarith
  have hkey : (Real.sqrt (t₁ ^ 2 + 8) - Real.sqrt (t₂ ^ 2 + 8)) *
      (Real.sqrt (t₁ ^ 2 + 8) + Real.sqrt (t₂ ^ 2 + 8)) <
      (t₂ - t₁) * (Real.sqrt (t₁ ^ 2 + 8) + Real.sqrt (t₂ ^ 2 + 8)) := by
    rw [hdiff]
    nlinarith [hsum_lt.1, hsum_lt.2]
  nlinarith

private noncomputable def ratio_r (y : ℝ) : ℝ :=
  (Real.sqrt (y ^ 2 + 6 * y + 1) - (1 - y)) / (Real.sqrt (y ^ 2 + 6 * y + 1) + (1 - y))

private noncomputable def ratio_BA (y : ℝ) : ℝ :=
  (1 + 3 * y - Real.sqrt (y ^ 2 + 6 * y + 1)) / (1 + 3 * y + Real.sqrt (y ^ 2 + 6 * y + 1))

private lemma ratio_r_pos {y : ℝ} (hy : 0 < y) : 0 < ratio_r y := by
  unfold ratio_r
  have hD : 0 < y ^ 2 + 6 * y + 1 := by nlinarith
  have hDsq : Real.sqrt (y ^ 2 + 6 * y + 1) ^ 2 = y ^ 2 + 6 * y + 1 := Real.sq_sqrt hD.le
  have hDpos : 0 < Real.sqrt (y ^ 2 + 6 * y + 1) := Real.sqrt_pos.mpr hD
  exact div_pos (by nlinarith) (by nlinarith)

private lemma ratio_BA_pos {y : ℝ} (hy : 0 < y) : 0 < ratio_BA y := by
  unfold ratio_BA
  have hD : 0 < y ^ 2 + 6 * y + 1 := by nlinarith
  have hDsq : Real.sqrt (y ^ 2 + 6 * y + 1) ^ 2 = y ^ 2 + 6 * y + 1 := Real.sq_sqrt hD.le
  have hDpos : 0 < Real.sqrt (y ^ 2 + 6 * y + 1) := Real.sqrt_pos.mpr hD
  exact div_pos (by nlinarith) (by nlinarith)

private lemma ratio_r_strictMono : StrictMonoOn ratio_r (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  simp only [Set.mem_Ioi] at hy₁ hy₂
  have hrew : ∀ y : ℝ, 0 < y →
      ratio_r y = (Real.sqrt (((y - 1) / Real.sqrt y) ^ 2 + 8) + (y - 1) / Real.sqrt y) ^ 2 / 8 := by
    intro y hy
    unfold ratio_r
    have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    have hsysq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    have hD : 0 < y ^ 2 + 6 * y + 1 := by nlinarith
    set D := Real.sqrt (y ^ 2 + 6 * y + 1)
    have hDsq : D ^ 2 = y ^ 2 + 6 * y + 1 := Real.sq_sqrt hD.le
    have hDpos : 0 < D := Real.sqrt_pos.mpr hD
    have hsq_eq : Real.sqrt (((y - 1) / Real.sqrt y) ^ 2 + 8) = D / Real.sqrt y := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      field_simp
      nlinarith
    rw [hsq_eq]
    have hden : D + (1 - y) ≠ 0 := by nlinarith
    field_simp
    nlinarith
  rw [hrew y₁ hy₁, hrew y₂ hy₂]
  have ht : (y₁ - 1) / Real.sqrt y₁ < (y₂ - 1) / Real.sqrt y₂ := by
    have hs1 : 0 < Real.sqrt y₁ := Real.sqrt_pos.mpr hy₁
    have hs2 : 0 < Real.sqrt y₂ := Real.sqrt_pos.mpr hy₂
    have hslt : Real.sqrt y₁ < Real.sqrt y₂ := Real.sqrt_lt_sqrt hy₁.le hlt
    have h1 : (y₁ - 1) / Real.sqrt y₁ = Real.sqrt y₁ - 1 / Real.sqrt y₁ := by
      field_simp; rw [Real.sq_sqrt hy₁.le]
    have h2 : (y₂ - 1) / Real.sqrt y₂ = Real.sqrt y₂ - 1 / Real.sqrt y₂ := by
      field_simp; rw [Real.sq_sqrt hy₂.le]
    rw [h1, h2]
    have hinv : 1 / Real.sqrt y₂ < 1 / Real.sqrt y₁ := one_div_lt_one_div_of_lt hs1 hslt
    linarith
  have hval := strictMono_sqrt_add_id ht
  have hpos1 : 0 < Real.sqrt (((y₁ - 1) / Real.sqrt y₁) ^ 2 + 8) + (y₁ - 1) / Real.sqrt y₁ := by
    have hsq : Real.sqrt (((y₁ - 1) / Real.sqrt y₁) ^ 2 + 8) ^ 2 =
        ((y₁ - 1) / Real.sqrt y₁) ^ 2 + 8 := Real.sq_sqrt (by positivity)
    have hpos : 0 < Real.sqrt (((y₁ - 1) / Real.sqrt y₁) ^ 2 + 8) := Real.sqrt_pos.mpr (by positivity)
    nlinarith
  nlinarith

private lemma ratio_BA_strictMono : StrictMonoOn ratio_BA (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  simp only [Set.mem_Ioi] at hy₁ hy₂
  have hrew : ∀ y : ℝ, 0 < y →
      ratio_BA y = 8 / (1 / y + 3 + Real.sqrt ((1 / y) ^ 2 + 6 * (1 / y) + 1)) ^ 2 := by
    intro y hy
    unfold ratio_BA
    have hD : 0 < y ^ 2 + 6 * y + 1 := by nlinarith
    set D := Real.sqrt (y ^ 2 + 6 * y + 1)
    have hDsq : D ^ 2 = y ^ 2 + 6 * y + 1 := Real.sq_sqrt hD.le
    have hDpos : 0 < D := Real.sqrt_pos.mpr hD
    have hsq_eq : Real.sqrt ((1 / y) ^ 2 + 6 * (1 / y) + 1) = D / y := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      field_simp
      nlinarith
    rw [hsq_eq]
    have hden1 : 1 + 3 * y + D ≠ 0 := by positivity
    have hden2 : 1 / y + 3 + D / y ≠ 0 := by positivity
    field_simp
    nlinarith
  rw [hrew y₁ hy₁, hrew y₂ hy₂]
  have hs : 1 / y₂ < 1 / y₁ := one_div_lt_one_div_of_lt hy₁ hlt
  have hsq : Real.sqrt ((1 / y₂) ^ 2 + 6 * (1 / y₂) + 1) <
      Real.sqrt ((1 / y₁) ^ 2 + 6 * (1 / y₁) + 1) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    have : 0 < 1 / y₂ := by positivity
    nlinarith
  have hden2_pos : 0 < 1 / y₂ + 3 + Real.sqrt ((1 / y₂) ^ 2 + 6 * (1 / y₂) + 1) := by positivity
  have hden_lt : 1 / y₂ + 3 + Real.sqrt ((1 / y₂) ^ 2 + 6 * (1 / y₂) + 1) <
      1 / y₁ + 3 + Real.sqrt ((1 / y₁) ^ 2 + 6 * (1 / y₁) + 1) := by linarith
  have hsq_lt : (1 / y₂ + 3 + Real.sqrt ((1 / y₂) ^ 2 + 6 * (1 / y₂) + 1)) ^ 2 <
      (1 / y₁ + 3 + Real.sqrt ((1 / y₁) ^ 2 + 6 * (1 / y₁) + 1)) ^ 2 := by nlinarith
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) hsq_lt

private lemma p_zero_iff_ratio_of_pos_even {n : ℕ} (heven : n % 2 = 0) {y : ℝ} (hy : 0 < y) :
    p n y = 0 ↔ ratio_BA y * (ratio_r y) ^ n = 1 := by
  have hD : 0 < y ^ 2 + 6 * y + 1 := by nlinarith
  have hform := p_closed_form_pos_disc n hD
  set D := Real.sqrt (y ^ 2 + 6 * y + 1)
  have hDpos : 0 < D := Real.sqrt_pos.mpr hD
  have hDsq : D ^ 2 = y ^ 2 + 6 * y + 1 := Real.sq_sqrt hD.le
  set rp := (1 - y + D) / 2
  set rm := (1 - y - D) / 2
  set A := (1 + 3 * y + D) / (2 * D)
  set B := (-1 - 3 * y + D) / (2 * D)
  change p n y = A * rp ^ n + B * rm ^ n at hform
  have hDgt1 : |1 - y| < D := by rw [abs_lt]; constructor <;> nlinarith
  have hrp_pos : 0 < rp := by dsimp [rp]; linarith [(abs_lt.mp hDgt1).1, (abs_lt.mp hDgt1).2]
  have hApos : 0 < A := by dsimp [A]; positivity
  have hrm_even : rm ^ n = (-rm) ^ n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [pow_mul, pow_mul, neg_sq]
  have hr_eq : ratio_r y = (-rm) / rp := by
    unfold ratio_r; dsimp [rm, rp, D]; field_simp; ring
  have hBA_eq : ratio_BA y = (-B) / A := by
    unfold ratio_BA; dsimp [A, B, D]; field_simp; ring
  rw [hform, hrm_even, hr_eq, hBA_eq]
  rw [div_pow (-rm) rp n]
  have hrp_pow_ne : rp ^ n ≠ 0 := ne_of_gt (pow_pos hrp_pos n)
  have hA_ne : A ≠ 0 := ne_of_gt hApos
  constructor
  · intro h
    have h1 : (-B) * (-rm) ^ n = A * rp ^ n := by linarith
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hA_ne hrp_pow_ne)]
    exact h1
  · intro h
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hA_ne hrp_pow_ne)] at h
    linarith

private lemma p_four_neg_of_even {n : ℕ} (heven : n % 2 = 0) (hn : 2 ≤ n) :
    p n 4 < 0 := by
  have hD : 0 < (4 : ℝ) ^ 2 + 6 * 4 + 1 := by norm_num
  have hform := p_closed_form_pos_disc n hD
  set D := Real.sqrt ((4 : ℝ) ^ 2 + 6 * 4 + 1)
  have hDsq : D ^ 2 = 41 := by dsimp [D]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hDgt6 : 6 < D := by
    have hpos : 0 ≤ D := Real.sqrt_nonneg _
    nlinarith
  set rp := (1 - 4 + D) / 2
  set rm := (1 - 4 - D) / 2
  set A := (1 + 3 * 4 + D) / (2 * D)
  set B := (-1 - 3 * 4 + D) / (2 * D)
  change p n 4 = A * rp ^ n + B * rm ^ n at hform
  have hrp_pos : 0 < rp := by dsimp [rp]; linarith
  have hrm_gt_rp : rp < -rm := by dsimp [rp, rm]; linarith
  have hApos : 0 < A := by dsimp [A]; positivity
  have hBneg : B < 0 := by dsimp [B]; exact div_neg_of_neg_of_pos (by nlinarith) (by linarith)
  have hp2 : p 2 4 = -7 := by
    rw [p_rec, p_one, p_zero]; norm_num
  have h2form := p_closed_form_pos_disc 2 hD
  have hbase : A * rp ^ 2 < (-B) * (-rm) ^ 2 := by
    have : A * rp ^ 2 + B * rm ^ 2 = -7 := by
      rw [← hp2]; simpa [D, rp, rm, A, B] using h2form.symm
    have hsq : rm ^ 2 = (-rm) ^ 2 := by ring
    linarith
  have hrm_even : rm ^ n = (-rm) ^ n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [pow_mul, pow_mul, neg_sq]
  have hpow_le : rp ^ (n - 2) ≤ (-rm) ^ (n - 2) :=
    pow_le_pow_left₀ hrp_pos.le hrm_gt_rp.le (n - 2)
  have hpow_eq1 : rp ^ n = rp ^ 2 * rp ^ (n - 2) := by
    rw [← pow_add, Nat.add_sub_cancel' hn]
  have hpow_eq2 : (-rm) ^ n = (-rm) ^ 2 * (-rm) ^ (n - 2) := by
    rw [← pow_add, Nat.add_sub_cancel' hn]
  rw [hform, hrm_even, hpow_eq1, hpow_eq2]
  have hpos1 : 0 < rp ^ (n - 2) := pow_pos hrp_pos (n - 2)
  have hpos2 : 0 < (-B) * (-rm) ^ 2 := by nlinarith
  nlinarith

private lemma existsUnique_pos_root_of_even {n : ℕ} (heven : n % 2 = 0) (hn : 2 ≤ n) :
    ∃! y : ℝ, 0 < y ∧ p n y = 0 := by
  -- Existence via IVT on [0, 4]
  have hcont : Continuous (fun y => p n y) := (P n).continuous
  have h0 : p n 0 = 1 := p_eval_zero n
  have h4 : p n 4 < 0 := p_four_neg_of_even heven hn
  have hmem : (0 : ℝ) ∈ Set.Icc (p n 4) (p n 0) := ⟨h4.le, by linarith⟩
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 4)
    hcont.continuousOn hmem
  have hy₀_pos : 0 < y₀ := by
    rcases eq_or_lt_of_le hy₀_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨y₀, ⟨hy₀_pos, hy₀_eq⟩, ?_⟩
  -- Uniqueness via strict monotonicity of ratio_BA * ratio_r^n
  intro y ⟨hy_pos, hy_eq⟩
  have hmono : StrictMonoOn (fun x => ratio_BA x * (ratio_r x) ^ n) (Set.Ioi 0) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have h1 := ratio_BA_strictMono hx₁ hx₂ hlt
    have h2 := ratio_r_strictMono hx₁ hx₂ hlt
    have hBA1 := ratio_BA_pos hx₁
    have hr1 := ratio_r_pos hx₁
    have hr2 := ratio_r_pos hx₂
    have hpow : (ratio_r x₁) ^ n < (ratio_r x₂) ^ n :=
      pow_lt_pow_left₀ h2 hr1.le (by omega)
    nlinarith [pow_pos hr1 n, pow_pos hr2 n]
  have hval1 : ratio_BA y * (ratio_r y) ^ n = 1 :=
    (p_zero_iff_ratio_of_pos_even heven hy_pos).mp hy_eq
  have hval2 : ratio_BA y₀ * (ratio_r y₀) ^ n = 1 :=
    (p_zero_iff_ratio_of_pos_even heven hy₀_pos).mp hy₀_eq
  exact hmono.injOn hy_pos hy₀_pos (hval1.trans hval2.symm)

/-! ### Section 4: Trigonometric closed form and phase analysis in the oscillatory regime -/

private noncomputable def uLo : ℝ := Real.sqrt 2 - 1
private noncomputable def uHi : ℝ := Real.sqrt 2 + 1

private lemma uLo_pos : 0 < uLo := by
  unfold uLo
  have : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

private lemma uLo_lt_one : uLo < 1 := by
  unfold uLo
  have : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

private lemma one_lt_uHi : 1 < uHi := by
  unfold uHi
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma uLo_sq : uLo ^ 2 = 3 - 2 * Real.sqrt 2 := by
  unfold uLo
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma uHi_sq : uHi ^ 2 = 3 + 2 * Real.sqrt 2 := by
  unfold uHi
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma poly_pos_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo uLo uHi) :
    0 < 6 * u ^ 2 - u ^ 4 - 1 := by
  have hu_pos : 0 < u := lt_trans uLo_pos hu.1
  have h1 : uLo ^ 2 < u ^ 2 := by nlinarith [uLo_pos, hu.1]
  have h2 : u ^ 2 < uHi ^ 2 := by nlinarith [hu.2]
  rw [uLo_sq] at h1
  rw [uHi_sq] at h2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

private noncomputable def argTheta (u : ℝ) : ℝ := (1 + u ^ 2) / (2 * Real.sqrt 2 * u)
private noncomputable def argAlpha (u : ℝ) : ℝ := (1 - 3 * u ^ 2) / (2 * Real.sqrt 2 * u ^ 2)
private noncomputable def theta (u : ℝ) : ℝ := Real.arccos (argTheta u)
private noncomputable def alpha (u : ℝ) : ℝ := Real.arccos (argAlpha u)
private noncomputable def phase (n : ℕ) (u : ℝ) : ℝ := (n : ℝ) * theta u + alpha u

private lemma argTheta_sq_sub (u : ℝ) (hu : u ≠ 0) :
    1 - (argTheta u) ^ 2 = (6 * u ^ 2 - u ^ 4 - 1) / (8 * u ^ 2) := by
  unfold argTheta
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp
  nlinarith

private lemma argAlpha_sq_sub (u : ℝ) (hu : u ≠ 0) :
    1 - (argAlpha u) ^ 2 = (6 * u ^ 2 - u ^ 4 - 1) / (8 * u ^ 4) := by
  unfold argAlpha
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp
  nlinarith

private lemma argTheta_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo uLo uHi) :
    argTheta u ∈ Set.Ioo (-1) 1 := by
  have hupos : 0 < u := lt_trans uLo_pos hu.1
  have hpoly := poly_pos_of_mem_Ioo hu
  have hsq : 1 - (argTheta u) ^ 2 > 0 := by
    rw [argTheta_sq_sub u (ne_of_gt hupos)]
    positivity
  exact ⟨by nlinarith, by nlinarith⟩

private lemma argAlpha_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo uLo uHi) :
    argAlpha u ∈ Set.Ioo (-1) 1 := by
  have hupos : 0 < u := lt_trans uLo_pos hu.1
  have hpoly := poly_pos_of_mem_Ioo hu
  have hsq : 1 - (argAlpha u) ^ 2 > 0 := by
    rw [argAlpha_sq_sub u (ne_of_gt hupos)]
    positivity
  exact ⟨by nlinarith, by nlinarith⟩

private lemma sin_theta_eq {u : ℝ} (hu : u ∈ Set.Ioo uLo uHi) :
    Real.sin (theta u) = Real.sqrt (6 * u ^ 2 - u ^ 4 - 1) / (2 * Real.sqrt 2 * u) := by
  have hupos : 0 < u := lt_trans uLo_pos hu.1
  have hpoly := poly_pos_of_mem_Ioo hu
  unfold theta
  rw [Real.sin_arccos, argTheta_sq_sub u (ne_of_gt hupos)]
  rw [Real.sqrt_div hpoly.le]
  congr 1
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma sin_alpha_eq {u : ℝ} (hu : u ∈ Set.Ioo uLo uHi) :
    Real.sin (alpha u) = Real.sqrt (6 * u ^ 2 - u ^ 4 - 1) / (2 * Real.sqrt 2 * u ^ 2) := by
  have hupos : 0 < u := lt_trans uLo_pos hu.1
  have hpoly := poly_pos_of_mem_Ioo hu
  unfold alpha
  rw [Real.sin_arccos, argAlpha_sq_sub u (ne_of_gt hupos)]
  rw [Real.sqrt_div hpoly.le]
  congr 1
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma sin_theta_pos {u : ℝ} (hu : u ∈ Set.Ioo uLo uHi) :
    0 < Real.sin (theta u) := by
  rw [sin_theta_eq hu]
  have hupos : 0 < u := lt_trans uLo_pos hu.1
  have hpoly := poly_pos_of_mem_Ioo hu
  positivity

private lemma cos_theta_eq {u : ℝ} (hu : u ∈ Set.Ioo uLo uHi) :
    Real.cos (theta u) = argTheta u := by
  have h := argTheta_mem_Ioo hu
  exact Real.cos_arccos h.1.le h.2.le

private lemma cos_alpha_eq {u : ℝ} (hu : u ∈ Set.Ioo uLo uHi) :
    Real.cos (alpha u) = argAlpha u := by
  have h := argAlpha_mem_Ioo hu
  exact Real.cos_arccos h.1.le h.2.le

private lemma p_trig_identity (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo uLo uHi) :
    p n (-u ^ 2) * Real.sin (theta u) =
      (Real.sqrt 2 * u) ^ n * u * Real.sin (phase n u) := by
  have hupos : 0 < u := lt_trans uLo_pos hu.1
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hst := sin_theta_eq hu
  have hsa := sin_alpha_eq hu
  have hct := cos_theta_eq hu
  have hca := cos_alpha_eq hu
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      rw [p_zero, pow_zero, one_mul, one_mul]
      simp only [phase, Nat.cast_zero, zero_mul, zero_add]
      rw [hst, hsa]
      field_simp
    | 1 =>
      rw [p_one, pow_one]
      simp only [phase, Nat.cast_one, one_mul]
      rw [Real.sin_add, hst, hsa, hct, hca]
      unfold argTheta argAlpha
      field_simp
      ring
    | m + 2 =>
      rw [p_rec]
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have htrig : Real.sin (phase (m + 2) u) + Real.sin (phase m u) =
          2 * Real.cos (theta u) * Real.sin (phase (m + 1) u) := by
        have h1 : phase (m + 2) u = phase (m + 1) u + theta u := by
          unfold phase; push_cast; ring
        have h2' : phase m u = phase (m + 1) u - theta u := by
          unfold phase; push_cast; ring
        rw [h1, h2', Real.sin_add, Real.sin_sub]
        ring
      have hsin2 : Real.sin (phase (m + 2) u) =
          2 * argTheta u * Real.sin (phase (m + 1) u) - Real.sin (phase m u) := by
        rw [← hct]; linarith
      rw [hsin2]
      have hfactor1 : ((1 - -u ^ 2) * p (m + 1) (-u ^ 2) + 2 * -u ^ 2 * p m (-u ^ 2)) *
          Real.sin (theta u) =
          (1 + u ^ 2) * (p (m + 1) (-u ^ 2) * Real.sin (theta u)) -
          2 * u ^ 2 * (p m (-u ^ 2) * Real.sin (theta u)) := by ring
      rw [hfactor1, ih1, ih0]
      unfold argTheta
      have hpow1 : (Real.sqrt 2 * u) ^ (m + 2) = (Real.sqrt 2 * u) * (Real.sqrt 2 * u) ^ (m + 1) := by ring
      have hpow2 : (Real.sqrt 2 * u) ^ (m + 2) = (Real.sqrt 2 * u) ^ 2 * (Real.sqrt 2 * u) ^ m := by ring
      have hsq : (Real.sqrt 2 * u) ^ 2 = 2 * u ^ 2 := by nlinarith
      have hlin : (Real.sqrt 2 * u) * (2 * ((1 + u ^ 2) / (2 * Real.sqrt 2 * u))) = 1 + u ^ 2 := by
        field_simp
      calc (1 + u ^ 2) * ((Real.sqrt 2 * u) ^ (m + 1) * u * Real.sin (phase (m + 1) u)) -
            2 * u ^ 2 * ((Real.sqrt 2 * u) ^ m * u * Real.sin (phase m u))
          = ((Real.sqrt 2 * u) * (2 * ((1 + u ^ 2) / (2 * Real.sqrt 2 * u)))) *
              ((Real.sqrt 2 * u) ^ (m + 1) * u * Real.sin (phase (m + 1) u)) -
            (Real.sqrt 2 * u) ^ 2 * ((Real.sqrt 2 * u) ^ m * u * Real.sin (phase m u)) := by
            rw [hlin, hsq]
        _ = (Real.sqrt 2 * u) ^ (m + 2) * u *
              (2 * ((1 + u ^ 2) / (2 * Real.sqrt 2 * u)) * Real.sin (phase (m + 1) u) -
                Real.sin (phase m u)) := by
            rw [hpow1]
            have hpow3 : (Real.sqrt 2 * u) * (Real.sqrt 2 * u) ^ (m + 1) =
                (Real.sqrt 2 * u) ^ 2 * (Real.sqrt 2 * u) ^ m := by ring
            linear_combination -hpow3 * u * Real.sin (phase m u)

private lemma p_neg_sq_eq_zero_iff (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo uLo uHi) :
    p n (-u ^ 2) = 0 ↔ ∃ k : ℤ, phase n u = k * Real.pi := by
  have hupos : 0 < u := lt_trans uLo_pos hu.1
  have hst : 0 < Real.sin (theta u) := sin_theta_pos hu
  have hcoef : 0 < (Real.sqrt 2 * u) ^ n * u := by positivity
  have hid := p_trig_identity n hu
  have hsin : Real.sin (phase n u) = 0 ↔ ∃ k : ℤ, phase n u = k * Real.pi := by
    simpa [eq_comm] using Real.sin_eq_zero_iff (x := phase n u)
  rw [← hsin]
  constructor
  · intro h
    rw [h, zero_mul] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_left (ne_of_gt hcoef)
  · intro h
    rw [h, mul_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_right (ne_of_gt hst)

private lemma hasDerivAt_theta {u : ℝ} (hu : u ∈ Set.Ioo uLo uHi) :
    HasDerivAt theta ((1 - u ^ 2) / (u * Real.sqrt (6 * u ^ 2 - u ^ 4 - 1))) u := by
  have hupos : 0 < u := lt_trans uLo_pos hu.1
  have hune : u ≠ 0 := ne_of_gt hupos
  have hpoly := poly_pos_of_mem_Ioo hu
  have harg := argTheta_mem_Ioo hu
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have harg_deriv : HasDerivAt argTheta ((u ^ 2 - 1) / (2 * Real.sqrt 2 * u ^ 2)) u := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u := by
      have hp := (hasDerivAt_pow 2 u).const_add (1 : ℝ)
      exact hp.congr_deriv (by ring)
    have h2' : HasDerivAt (fun x : ℝ => 2 * Real.sqrt 2 * x) (2 * Real.sqrt 2) u := by
      have hp := (hasDerivAt_id u).const_mul (2 * Real.sqrt 2)
      exact hp.congr_deriv (by ring)
    have hq : HasDerivAt argTheta
        ((2 * u * (2 * Real.sqrt 2 * u) - (1 + u ^ 2) * (2 * Real.sqrt 2)) / (2 * Real.sqrt 2 * u) ^ 2) u :=
      h1.div h2' (by positivity)
    exact hq.congr_deriv (by field_simp; ring)
  have harc : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - (argTheta u) ^ 2))) (argTheta u) :=
    Real.hasDerivAt_arccos (ne_of_gt harg.1) (ne_of_lt harg.2)
  have hcomp : HasDerivAt theta
      (-(1 / Real.sqrt (1 - (argTheta u) ^ 2)) * ((u ^ 2 - 1) / (2 * Real.sqrt 2 * u ^ 2))) u :=
    harc.comp u harg_deriv
  refine hcomp.congr_deriv ?_
  have hsq : Real.sqrt (1 - (argTheta u) ^ 2) =
      Real.sqrt (6 * u ^ 2 - u ^ 4 - 1) / (2 * Real.sqrt 2 * u) := by
    rw [argTheta_sq_sub u hune, Real.sqrt_div hpoly.le]
    congr 1
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    nlinarith
  rw [hsq]
  have hsp : Real.sqrt (6 * u ^ 2 - u ^ 4 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpoly)
  field_simp
  ring

private lemma hasDerivAt_alpha {u : ℝ} (hu : u ∈ Set.Ioo uLo uHi) :
    HasDerivAt alpha (2 / (u * Real.sqrt (6 * u ^ 2 - u ^ 4 - 1))) u := by
  have hupos : 0 < u := lt_trans uLo_pos hu.1
  have hune : u ≠ 0 := ne_of_gt hupos
  have hpoly := poly_pos_of_mem_Ioo hu
  have harg := argAlpha_mem_Ioo hu
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have harg_deriv : HasDerivAt argAlpha (-1 / (Real.sqrt 2 * u ^ 3)) u := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - 3 * x ^ 2) (-6 * u) u := by
      have hp := ((hasDerivAt_pow 2 u).const_mul (3 : ℝ)).const_sub (1 : ℝ)
      exact hp.congr_deriv (by ring)
    have h2' : HasDerivAt (fun x : ℝ => 2 * Real.sqrt 2 * x ^ 2) (4 * Real.sqrt 2 * u) u := by
      have hp := (hasDerivAt_pow 2 u).const_mul (2 * Real.sqrt 2)
      exact hp.congr_deriv (by ring)
    have hq : HasDerivAt argAlpha
        ((-6 * u * (2 * Real.sqrt 2 * u ^ 2) - (1 - 3 * u ^ 2) * (4 * Real.sqrt 2 * u)) /
          (2 * Real.sqrt 2 * u ^ 2) ^ 2) u :=
      h1.div h2' (by positivity)
    exact hq.congr_deriv (by field_simp; ring)
  have harc : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - (argAlpha u) ^ 2))) (argAlpha u) :=
    Real.hasDerivAt_arccos (ne_of_gt harg.1) (ne_of_lt harg.2)
  have hcomp : HasDerivAt alpha
      (-(1 / Real.sqrt (1 - (argAlpha u) ^ 2)) * (-1 / (Real.sqrt 2 * u ^ 3))) u :=
    harc.comp u harg_deriv
  refine hcomp.congr_deriv ?_
  have hsq : Real.sqrt (1 - (argAlpha u) ^ 2) =
      Real.sqrt (6 * u ^ 2 - u ^ 4 - 1) / (2 * Real.sqrt 2 * u ^ 2) := by
    rw [argAlpha_sq_sub u hune, Real.sqrt_div hpoly.le]
    congr 1
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    nlinarith
  rw [hsq]
  have hsp : Real.sqrt (6 * u ^ 2 - u ^ 4 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpoly)
  field_simp

private lemma hasDerivAt_phase (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo uLo uHi) :
    HasDerivAt (phase n)
      (((n : ℝ) * (1 - u ^ 2) + 2) / (u * Real.sqrt (6 * u ^ 2 - u ^ 4 - 1))) u := by
  have h : HasDerivAt (phase n)
      ((n : ℝ) * ((1 - u ^ 2) / (u * Real.sqrt (6 * u ^ 2 - u ^ 4 - 1))) +
        2 / (u * Real.sqrt (6 * u ^ 2 - u ^ 4 - 1))) u :=
    ((hasDerivAt_theta hu).const_mul (n : ℝ)).add (hasDerivAt_alpha hu)
  exact h.congr_deriv (by ring)

private lemma continuousOn_phase (n : ℕ) : ContinuousOn (phase n) (Set.Icc uLo uHi) := by
  have hne : ∀ u ∈ Set.Icc uLo uHi, u ≠ 0 := fun u hu => ne_of_gt (lt_of_lt_of_le uLo_pos hu.1)
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have htheta : ContinuousOn theta (Set.Icc uLo uHi) := by
    apply Real.continuous_arccos.comp_continuousOn
    apply ContinuousOn.div
    · exact continuousOn_const.add (continuousOn_pow 2)
    · exact continuousOn_const.mul continuousOn_id
    · intro u hu; exact mul_ne_zero (mul_ne_zero two_ne_zero hs2) (hne u hu)
  have halpha : ContinuousOn alpha (Set.Icc uLo uHi) := by
    apply Real.continuous_arccos.comp_continuousOn
    apply ContinuousOn.div
    · exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_pow 2))
    · exact continuousOn_const.mul (continuousOn_pow 2)
    · intro u hu; exact mul_ne_zero (mul_ne_zero two_ne_zero hs2) (pow_ne_zero 2 (hne u hu))
  exact (continuousOn_const.mul htheta).add halpha

private lemma phase_uLo (n : ℕ) : phase n uLo = 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hu : uLo ≠ 0 := ne_of_gt uLo_pos
  have hu' : Real.sqrt 2 - 1 ≠ 0 := hu
  have husq' : 3 - 2 * Real.sqrt 2 ≠ 0 := by rw [← uLo_sq]; exact pow_ne_zero 2 hu
  have ht : argTheta uLo = 1 := by
    unfold argTheta
    rw [uLo_sq]
    unfold uLo
    rw [div_eq_one_iff_eq (by positivity)]
    nlinarith
  have ha : argAlpha uLo = 1 := by
    unfold argAlpha
    rw [uLo_sq]
    rw [div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero two_ne_zero hs2) husq')]
    nlinarith
  simp [phase, theta, alpha, ht, ha]

private lemma phase_uHi (n : ℕ) : phase n uHi = Real.pi := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hu : 0 < uHi := lt_trans zero_lt_one one_lt_uHi
  have husq' : 3 + 2 * Real.sqrt 2 ≠ 0 := by rw [← uHi_sq]; exact pow_ne_zero 2 (ne_of_gt hu)
  have ht : argTheta uHi = 1 := by
    unfold argTheta
    rw [uHi_sq]
    unfold uHi
    rw [div_eq_one_iff_eq (by positivity)]
    nlinarith
  have ha : argAlpha uHi = -1 := by
    unfold argAlpha
    rw [uHi_sq]
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hs2) husq')]
    nlinarith
  simp [phase, theta, alpha, ht, ha]

private lemma phase_one (n : ℕ) : phase n 1 = ((n + 3 : ℕ) : ℝ) * Real.pi / 4 := by
  have ht : argTheta 1 = Real.sqrt 2 / 2 := by
    unfold argTheta
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
    nlinarith
  have ha : argAlpha 1 = -(Real.sqrt 2 / 2) := by
    unfold argAlpha
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
    nlinarith
  have htheta1 : theta 1 = Real.pi / 4 := by
    unfold theta
    rw [ht, ← Real.cos_pi_div_four]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have halpha1 : alpha 1 = 3 * Real.pi / 4 := by
    unfold alpha
    rw [ha, Real.arccos_neg, ← Real.cos_pi_div_four,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    ring
  unfold phase
  rw [htheta1, halpha1]
  push_cast
  ring

private noncomputable def uStar (n : ℕ) : ℝ := Real.sqrt (1 + 2 / (n : ℝ))

private lemma one_lt_uStar {n : ℕ} (hn : 1 ≤ n) : 1 < uStar n := by
  unfold uStar
  rw [Real.lt_sqrt (by norm_num)]
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have : (0 : ℝ) < 2 / (n : ℝ) := by positivity
  linarith

private lemma uStar_lt_uHi {n : ℕ} (hn : 1 ≤ n) : uStar n < uHi := by
  unfold uStar
  rw [Real.sqrt_lt' (lt_trans zero_lt_one one_lt_uHi)]
  rw [uHi_sq]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiv : 2 / (n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hs2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

private lemma phase_strictMonoOn_left {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (phase n) (Set.Icc uLo (uStar n)) := by
  have hle : uLo ≤ uStar n := le_trans uLo_lt_one.le (one_lt_uStar hn).le
  apply strictMonoOn_of_deriv_pos (convex_Icc uLo (uStar n))
  · exact (continuousOn_phase n).mono (Set.Icc_subset_Icc_right (uStar_lt_uHi hn).le)
  · intro u hu
    rw [interior_Icc] at hu
    have hu_mid : u ∈ Set.Ioo uLo uHi := ⟨hu.1, lt_trans hu.2 (uStar_lt_uHi hn)⟩
    rw [(hasDerivAt_phase n hu_mid).deriv]
    have hupos : 0 < u := lt_trans uLo_pos hu.1
    have hpoly := poly_pos_of_mem_Ioo hu_mid
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have husq : u ^ 2 < 1 + 2 / (n : ℝ) := by
      have h1 : u ^ 2 < (uStar n) ^ 2 := by nlinarith [hu.2]
      rwa [uStar, Real.sq_sqrt (by positivity)] at h1
    have hnum : 0 < (n : ℝ) * (1 - u ^ 2) + 2 := by
      have : (n : ℝ) * u ^ 2 < (n : ℝ) * (1 + 2 / (n : ℝ)) :=
        mul_lt_mul_of_pos_left husq hn'
      have hsimp : (n : ℝ) * (1 + 2 / (n : ℝ)) = (n : ℝ) + 2 := by field_simp
      linarith
    positivity

private lemma phase_strictAntiOn_right {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (phase n) (Set.Icc (uStar n) uHi) := by
  have hlo : uLo < uStar n := lt_trans uLo_lt_one (one_lt_uStar hn)
  apply strictAntiOn_of_deriv_neg (convex_Icc (uStar n) uHi)
  · exact (continuousOn_phase n).mono (Set.Icc_subset_Icc_left hlo.le)
  · intro u hu
    rw [interior_Icc] at hu
    have hu_mid : u ∈ Set.Ioo uLo uHi := ⟨lt_trans hlo hu.1, hu.2⟩
    rw [(hasDerivAt_phase n hu_mid).deriv]
    have hupos : 0 < u := lt_trans uLo_pos hu_mid.1
    have hpoly := poly_pos_of_mem_Ioo hu_mid
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have husq : 1 + 2 / (n : ℝ) < u ^ 2 := by
      have h1 : (uStar n) ^ 2 < u ^ 2 := by
        have hupos' : 0 < uStar n := lt_trans zero_lt_one (one_lt_uStar hn)
        nlinarith [hu.1]
      rwa [uStar, Real.sq_sqrt (by positivity)] at h1
    have hnum : (n : ℝ) * (1 - u ^ 2) + 2 < 0 := by
      have : (n : ℝ) * (1 + 2 / (n : ℝ)) < (n : ℝ) * u ^ 2 :=
        mul_lt_mul_of_pos_left husq hn'
      have hsimp : (n : ℝ) * (1 + 2 / (n : ℝ)) = (n : ℝ) + 2 := by field_simp
      linarith
    exact div_neg_of_neg_of_pos hnum (by positivity)

private lemma phase_uStar_bounds {n : ℕ} (hn : 1 ≤ n) :
    ((n + 3 : ℕ) : ℝ) * Real.pi / 4 < phase n (uStar n) ∧
    phase n (uStar n) < ((n + 4 : ℕ) : ℝ) * Real.pi / 4 := by
  have h1mem : (1 : ℝ) ∈ Set.Icc uLo (uStar n) := ⟨uLo_lt_one.le, (one_lt_uStar hn).le⟩
  have hsmem : uStar n ∈ Set.Icc uLo (uStar n) :=
    ⟨le_trans uLo_lt_one.le (one_lt_uStar hn).le, le_rfl⟩
  have hlow : ((n + 3 : ℕ) : ℝ) * Real.pi / 4 < phase n (uStar n) := by
    rw [← phase_one n]
    exact phase_strictMonoOn_left hn h1mem hsmem (one_lt_uStar hn)
  have hmid : uStar n ∈ Set.Ioo uLo uHi :=
    ⟨lt_trans uLo_lt_one (one_lt_uStar hn), uStar_lt_uHi hn⟩
  have htheta_le : theta (uStar n) ≤ Real.pi / 4 := by
    unfold theta
    have hge : Real.cos (Real.pi / 4) ≤ argTheta (uStar n) := by
      rw [Real.cos_pi_div_four]
      unfold argTheta
      have hupos : 0 < uStar n := lt_trans zero_lt_one (one_lt_uStar hn)
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [sq_nonneg (uStar n - 1)]
    have hle1 : argTheta (uStar n) ≤ 1 := (argTheta_mem_Ioo hmid).2.le
    calc Real.arccos (argTheta (uStar n))
        ≤ Real.arccos (Real.cos (Real.pi / 4)) := Real.arccos_le_arccos hge
      _ = Real.pi / 4 := Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have halpha_lt : alpha (uStar n) < Real.pi := by
    unfold alpha
    have hgt : -1 < argAlpha (uStar n) := (argAlpha_mem_Ioo hmid).1
    calc Real.arccos (argAlpha (uStar n))
        < Real.arccos (-1) := Real.arccos_lt_arccos le_rfl hgt (argAlpha_mem_Ioo hmid).2.le
      _ = Real.pi := Real.arccos_neg_one
  have hhigh : phase n (uStar n) < ((n + 4 : ℕ) : ℝ) * Real.pi / 4 := by
    unfold phase
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast
    nlinarith
  exact ⟨hlow, hhigh⟩

/-! ### Section 5: Counting roots in the oscillatory interval -/

private lemma card_preimage_multiples_mono {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hmono : StrictMonoOn f (Set.Icc a b))
    {K : ℕ} (ha : f a = 0) (hb1 : (K : ℝ) * Real.pi < f b)
    (hb2 : f b < ((K + 1 : ℕ) : ℝ) * Real.pi)
    {S : Finset ℝ}
    (hS : ∀ u, u ∈ S ↔ u ∈ Set.Ioo a b ∧ ∃ k : ℤ, f u = k * Real.pi) :
    S.card = K := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbij : ∀ k ∈ Finset.Icc (1 : ℤ) (K : ℤ), ∃! u, u ∈ S ∧ f u = k * Real.pi := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hkK : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.2
    have hmem : (k : ℝ) * Real.pi ∈ Set.Icc (f a) (f b) := by
      rw [ha]; constructor <;> nlinarith
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hab.le hcont hmem
    have hu_gt : a < u := by
      rcases eq_or_lt_of_le hu_mem.1 with rfl | hlt
      · rw [ha] at hu_eq; nlinarith
      · exact hlt
    have hu_lt : u < b := by
      rcases eq_or_lt_of_le hu_mem.2 with rfl | hlt
      · nlinarith
      · exact hlt
    have huS : u ∈ S := (hS u).mpr ⟨⟨hu_gt, hu_lt⟩, k, hu_eq⟩
    refine ⟨u, ⟨huS, hu_eq⟩, ?_⟩
    intro v ⟨hvS, hv_eq⟩
    have hv_mem := ((hS v).mp hvS).1
    exact hmono.injOn ⟨hv_mem.1.le, hv_mem.2.le⟩ hu_mem (hv_eq.trans hu_eq.symm)
  have hcard : S.card = (Finset.Icc (1 : ℤ) (K : ℤ)).card := by
    apply Finset.card_bij (fun (u : ℝ) (hu : u ∈ S) =>
      (Classical.choose ((hS u).mp hu).2 : ℤ))
    · intro u hu
      have hspec : f u = ((Classical.choose ((hS u).mp hu).2 : ℤ) : ℝ) * Real.pi :=
        Classical.choose_spec ((hS u).mp hu).2
      have hu_mem := ((hS u).mp hu).1
      have hgt : f a < f u := hmono ⟨le_rfl, hab.le⟩ ⟨hu_mem.1.le, hu_mem.2.le⟩ hu_mem.1
      have hlt : f u < f b := hmono ⟨hu_mem.1.le, hu_mem.2.le⟩ ⟨hab.le, le_rfl⟩ hu_mem.2
      rw [ha, hspec] at hgt
      rw [hspec] at hlt
      set k : ℤ := Classical.choose ((hS u).mp hu).2
      have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith
      have hk_lt : (k : ℝ) < ((K + 1 : ℕ) : ℝ) := by nlinarith
      have hk1 : (1 : ℤ) ≤ k := by
        have : (0 : ℤ) < k := by exact_mod_cast hk_pos
        omega
      have hk2 : k ≤ (K : ℤ) := by
        have : k < (K : ℤ) + 1 := by exact_mod_cast hk_lt
        omega
      exact Finset.mem_Icc.mpr ⟨hk1, hk2⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := Classical.choose_spec ((hS u₁).mp hu₁).2
      have h2 := Classical.choose_spec ((hS u₂).mp hu₂).2
      rw [heq] at h1
      have hm1 := ((hS u₁).mp hu₁).1
      have hm2 := ((hS u₂).mp hu₂).1
      exact hmono.injOn ⟨hm1.1.le, hm1.2.le⟩ ⟨hm2.1.le, hm2.2.le⟩ (h1.trans h2.symm)
    · intro k hk
      obtain ⟨u, ⟨huS, hu_eq⟩, _⟩ := hbij k hk
      refine ⟨u, huS, ?_⟩
      have hspec := Classical.choose_spec ((hS u).mp huS).2
      have hmul : ((Classical.choose ((hS u).mp huS).2 : ℤ) : ℝ) * Real.pi = (k : ℝ) * Real.pi :=
        hspec.symm.trans hu_eq
      have hcast : ((Classical.choose ((hS u).mp huS).2 : ℤ) : ℝ) = (k : ℝ) :=
        mul_right_cancel₀ (ne_of_gt hpi) hmul
      exact_mod_cast hcast
  rw [hcard, Int.card_Icc]
  omega

private lemma card_preimage_multiples_anti {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hanti : StrictAntiOn f (Set.Icc a b))
    {K : ℕ} (hK : 1 ≤ K) (hb : f b = Real.pi) (ha1 : (K : ℝ) * Real.pi < f a)
    (ha2 : f a < ((K + 1 : ℕ) : ℝ) * Real.pi)
    {S : Finset ℝ}
    (hS : ∀ u, u ∈ S ↔ u ∈ Set.Ioo a b ∧ ∃ k : ℤ, f u = k * Real.pi) :
    S.card = K - 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbij : ∀ k ∈ Finset.Icc (2 : ℤ) (K : ℤ), ∃! u, u ∈ S ∧ f u = k * Real.pi := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hkK : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.2
    have hmem : (k : ℝ) * Real.pi ∈ Set.Icc (f b) (f a) := by
      rw [hb]; constructor <;> nlinarith
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc' hab.le hcont hmem
    have hu_gt : a < u := by
      rcases eq_or_lt_of_le hu_mem.1 with rfl | hlt
      · nlinarith
      · exact hlt
    have hu_lt : u < b := by
      rcases eq_or_lt_of_le hu_mem.2 with rfl | hlt
      · rw [hb] at hu_eq; nlinarith
      · exact hlt
    have huS : u ∈ S := (hS u).mpr ⟨⟨hu_gt, hu_lt⟩, k, hu_eq⟩
    refine ⟨u, ⟨huS, hu_eq⟩, ?_⟩
    intro v ⟨hvS, hv_eq⟩
    have hv_mem := ((hS v).mp hvS).1
    exact hanti.injOn ⟨hv_mem.1.le, hv_mem.2.le⟩ hu_mem (hv_eq.trans hu_eq.symm)
  have hcard : S.card = (Finset.Icc (2 : ℤ) (K : ℤ)).card := by
    apply Finset.card_bij (fun (u : ℝ) (hu : u ∈ S) =>
      (Classical.choose ((hS u).mp hu).2 : ℤ))
    · intro u hu
      have hspec : f u = ((Classical.choose ((hS u).mp hu).2 : ℤ) : ℝ) * Real.pi :=
        Classical.choose_spec ((hS u).mp hu).2
      have hu_mem := ((hS u).mp hu).1
      have hlt : f u < f a := hanti ⟨le_rfl, hab.le⟩ ⟨hu_mem.1.le, hu_mem.2.le⟩ hu_mem.1
      have hgt : f b < f u := hanti ⟨hu_mem.1.le, hu_mem.2.le⟩ ⟨hab.le, le_rfl⟩ hu_mem.2
      rw [hb, hspec] at hgt
      rw [hspec] at hlt
      set k : ℤ := Classical.choose ((hS u).mp hu).2
      have hk_gt1 : (1 : ℝ) < (k : ℝ) := by nlinarith
      have hk_lt : (k : ℝ) < ((K + 1 : ℕ) : ℝ) := by nlinarith
      have hk2 : (2 : ℤ) ≤ k := by
        have : (1 : ℤ) < k := by exact_mod_cast hk_gt1
        omega
      have hkK : k ≤ (K : ℤ) := by
        have : k < (K : ℤ) + 1 := by exact_mod_cast hk_lt
        omega
      exact Finset.mem_Icc.mpr ⟨hk2, hkK⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := Classical.choose_spec ((hS u₁).mp hu₁).2
      have h2 := Classical.choose_spec ((hS u₂).mp hu₂).2
      rw [heq] at h1
      have hm1 := ((hS u₁).mp hu₁).1
      have hm2 := ((hS u₂).mp hu₂).1
      exact hanti.injOn ⟨hm1.1.le, hm1.2.le⟩ ⟨hm2.1.le, hm2.2.le⟩ (h1.trans h2.symm)
    · intro k hk
      obtain ⟨u, ⟨huS, hu_eq⟩, _⟩ := hbij k hk
      refine ⟨u, huS, ?_⟩
      have hspec := Classical.choose_spec ((hS u).mp huS).2
      have hmul : ((Classical.choose ((hS u).mp huS).2 : ℤ) : ℝ) * Real.pi = (k : ℝ) * Real.pi :=
        hspec.symm.trans hu_eq
      have hcast : ((Classical.choose ((hS u).mp huS).2 : ℤ) : ℝ) = (k : ℝ) :=
        mul_right_cancel₀ (ne_of_gt hpi) hmul
      exact_mod_cast hcast
  rw [hcard, Int.card_Icc]
  omega

private lemma card_mid_roots {n : ℕ} (hn : 1 ≤ n) :
    ((P n).roots.toFinset.filter (fun y => -3 - 2 * Real.sqrt 2 < y ∧ y < -3 + 2 * Real.sqrt 2)).card =
      2 * ((n + 3) / 4) - 1 := by
  set Smid := (P n).roots.toFinset.filter (fun y => -3 - 2 * Real.sqrt 2 < y ∧ y < -3 + 2 * Real.sqrt 2)
  set U := Smid.image (fun y => Real.sqrt (-y))
  have hU_mem : ∀ u, u ∈ U ↔ u ∈ Set.Ioo uLo uHi ∧ ∃ k : ℤ, phase n u = k * Real.pi := by
    intro u
    constructor
    · intro hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
      simp only [Finset.mem_filter, mem_roots_toFinset_iff, Smid] at hy
      rcases hy with ⟨hp, hlo, hhi⟩
      have hy_neg : y < 0 := by
        have : Real.sqrt 2 < 3 / 2 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      have hu_Ioo : Real.sqrt (-y) ∈ Set.Ioo uLo uHi := by
        constructor
        · rw [← Real.sqrt_sq uLo_pos.le, uLo_sq]
          exact Real.sqrt_lt_sqrt (by linarith [uLo_sq, sq_nonneg uLo]) (by linarith)
        · rw [← Real.sqrt_sq (lt_trans zero_lt_one one_lt_uHi).le, uHi_sq]
          exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
      refine ⟨hu_Ioo, ?_⟩
      rw [← p_neg_sq_eq_zero_iff n hu_Ioo, Real.sq_sqrt (by linarith), neg_neg]
      exact hp
    · rintro ⟨hu_Ioo, hk⟩
      have hupos : 0 < u := lt_trans uLo_pos hu_Ioo.1
      refine Finset.mem_image.mpr ⟨-u ^ 2, ?_, by rw [neg_neg, Real.sqrt_sq hupos.le]⟩
      simp only [Finset.mem_filter, mem_roots_toFinset_iff, Smid]
      refine ⟨(p_neg_sq_eq_zero_iff n hu_Ioo).mpr hk, ?_, ?_⟩
      · have h2 : u ^ 2 < uHi ^ 2 := by nlinarith [hu_Ioo.2]
        rw [uHi_sq] at h2; linarith
      · have h1 : uLo ^ 2 < u ^ 2 := by nlinarith [uLo_pos, hu_Ioo.1]
        rw [uLo_sq] at h1; linarith
  have hcard_eq : Smid.card = U.card := by
    symm
    apply Finset.card_image_of_injOn
    intro y₁ hy₁ y₂ hy₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Smid] at hy₁ hy₂
    dsimp only at heq
    have hs2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h1 : 0 ≤ -y₁ := by linarith
    have h2 : 0 ≤ -y₂ := by linarith
    have hsq : Real.sqrt (-y₁) ^ 2 = Real.sqrt (-y₂) ^ 2 := by rw [heq]
    rw [Real.sq_sqrt h1, Real.sq_sqrt h2] at hsq
    linarith
  rw [hcard_eq]
  set K := (n + 3) / 4
  have hK1 : 1 ≤ K := by omega
  have hK_le : (K : ℝ) ≤ ((n + 3 : ℕ) : ℝ) / 4 := by
    have : 4 * K ≤ n + 3 := by omega
    have : (4 : ℝ) * (K : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hK_ge : ((n + 4 : ℕ) : ℝ) / 4 ≤ ((K + 1 : ℕ) : ℝ) := by
    have : n + 4 ≤ 4 * (K + 1) := by omega
    have : ((n + 4 : ℕ) : ℝ) ≤ 4 * ((K + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hbounds := phase_uStar_bounds hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM1 : (K : ℝ) * Real.pi < phase n (uStar n) := by
    have : (K : ℝ) * Real.pi ≤ ((n + 3 : ℕ) : ℝ) * Real.pi / 4 := by
      have := mul_le_mul_of_nonneg_right hK_le hpi.le
      linarith
    linarith
  have hM2 : phase n (uStar n) < ((K + 1 : ℕ) : ℝ) * Real.pi := by
    have : ((n + 4 : ℕ) : ℝ) * Real.pi / 4 ≤ ((K + 1 : ℕ) : ℝ) * Real.pi := by
      have := mul_le_mul_of_nonneg_right hK_ge hpi.le
      linarith
    linarith
  have huStar_not_mem : uStar n ∉ U := by
    intro hmem
    obtain ⟨_, k, hk⟩ := (hU_mem (uStar n)).mp hmem
    have h1 : (K : ℝ) < (k : ℝ) := by nlinarith
    have h2 : (k : ℝ) < ((K + 1 : ℕ) : ℝ) := by nlinarith
    have h1' : (K : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (K : ℤ) + 1 := by exact_mod_cast h2
    omega
  set UL := U.filter (· < uStar n)
  set UR := U.filter (uStar n < ·)
  have hsplit : U = UL ∪ UR := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, UL, UR]
    constructor
    · intro hu
      rcases lt_trichotomy u (uStar n) with hlt | rfl | hgt
      · exact Or.inl ⟨hu, hlt⟩
      · exact absurd hu huStar_not_mem
      · exact Or.inr ⟨hu, hgt⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have hdisj : Disjoint UL UR := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_filter, UL, UR] at h1 h2
    linarith
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hUL : UL.card = K := by
    apply card_preimage_multiples_mono (lt_trans uLo_lt_one (one_lt_uStar hn))
      ((continuousOn_phase n).mono (Set.Icc_subset_Icc_right (uStar_lt_uHi hn).le))
      (phase_strictMonoOn_left hn) (phase_uLo n) hM1 hM2
    intro u
    simp only [Finset.mem_filter, hU_mem, Set.mem_Ioo, UL]
    constructor
    · rintro ⟨⟨⟨h1, _⟩, hk⟩, h2⟩; exact ⟨⟨h1, h2⟩, hk⟩
    · rintro ⟨⟨h1, h2⟩, hk⟩; exact ⟨⟨⟨h1, lt_trans h2 (uStar_lt_uHi hn)⟩, hk⟩, h2⟩
  have hUR : UR.card = K - 1 := by
    apply card_preimage_multiples_anti (uStar_lt_uHi hn)
      ((continuousOn_phase n).mono (Set.Icc_subset_Icc_left (lt_trans uLo_lt_one (one_lt_uStar hn)).le))
      (phase_strictAntiOn_right hn) hK1 (phase_uHi n) hM1 hM2
    intro u
    simp only [Finset.mem_filter, hU_mem, Set.mem_Ioo, UR]
    constructor
    · rintro ⟨⟨⟨_, h2⟩, hk⟩, h1⟩; exact ⟨⟨h1, h2⟩, hk⟩
    · rintro ⟨⟨h1, h2⟩, hk⟩
      exact ⟨⟨⟨lt_trans (lt_trans uLo_lt_one (one_lt_uStar hn)) h1, h2⟩, hk⟩, h1⟩
  rw [hUL, hUR]
  omega

/-! ### Section 6: Assembly and main theorem -/

private lemma card_pos_roots {n : ℕ} (hn : 1 ≤ n) :
    ((P n).roots.toFinset.filter (fun y => 0 < y)).card =
      if n % 2 = 0 then 1 else 0 := by
  by_cases heven : n % 2 = 0
  · rw [if_pos heven]
    have hn2 : 2 ≤ n := by omega
    obtain ⟨y₀, ⟨hy₀_pos, hy₀_eq⟩, hy₀_uniq⟩ := existsUnique_pos_root_of_even heven hn2
    have hset : (P n).roots.toFinset.filter (fun y => 0 < y) = {y₀} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton, mem_roots_toFinset_iff]
      constructor
      · rintro ⟨hp, hpos⟩; exact hy₀_uniq y ⟨hpos, hp⟩
      · rintro rfl; exact ⟨hy₀_eq, hy₀_pos⟩
    rw [hset, Finset.card_singleton]
  · rw [if_neg heven]
    have hodd : n % 2 = 1 := by omega
    have hset : (P n).roots.toFinset.filter (fun y => 0 < y) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, mem_roots_toFinset_iff]
      rintro ⟨hp, hpos⟩
      exact ne_of_gt (p_pos_of_pos_odd hodd hpos) hp
    rw [hset, Finset.card_empty]

private lemma roots_partition (n : ℕ) :
    (P n).roots.toFinset =
      (P n).roots.toFinset.filter (fun y => -3 - 2 * Real.sqrt 2 < y ∧ y < -3 + 2 * Real.sqrt 2) ∪
      (P n).roots.toFinset.filter (fun y => 0 < y) := by
  ext y
  simp only [Finset.mem_union, Finset.mem_filter, mem_roots_toFinset_iff]
  constructor
  · intro hp
    rcases lt_trichotomy y 0 with hneg | rfl | hpos
    · by_cases hD : 0 ≤ y ^ 2 + 6 * y + 1
      · exact absurd hp (p_ne_zero_of_neg_disc_nonneg n hneg hD)
      · push Not at hD
        left
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hfact : (y + 3 + 2 * Real.sqrt 2) * (y + 3 - 2 * Real.sqrt 2) = y ^ 2 + 6 * y + 1 := by
          nlinarith
        refine ⟨hp, ?_, ?_⟩
        · by_contra hle; push Not at hle; nlinarith
        · by_contra hge; push Not at hge; nlinarith
    · rw [p_eval_zero] at hp; norm_num at hp
    · exact Or.inr ⟨hp, hpos⟩
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp

private lemma roots_partition_disjoint (n : ℕ) :
    Disjoint
      ((P n).roots.toFinset.filter (fun y => -3 - 2 * Real.sqrt 2 < y ∧ y < -3 + 2 * Real.sqrt 2))
      ((P n).roots.toFinset.filter (fun y => 0 < y)) := by
  rw [Finset.disjoint_left]
  intro y h1 h2
  simp only [Finset.mem_filter] at h1 h2
  have hs2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem main_proof : ∀ n : ℕ, (P n).roots.toFinset.card = A285869 n := by
  intro n
  cases n with
  | zero =>
    have hP0 : P 0 = 1 := by
      unfold P
      simp [grs, r, wt]
    rw [hP0, Polynomial.roots_one]
    simp [A285869]
  | succ m =>
    have hn : 1 ≤ m + 1 := by omega
    rw [roots_partition (m + 1), Finset.card_union_of_disjoint (roots_partition_disjoint (m + 1)),
      card_mid_roots hn, card_pos_roots hn]
    unfold A285869
    split_ifs <;> omega

end OMA.A347171Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a347171.main :=
  OMA.A347171Proof.main_proof
