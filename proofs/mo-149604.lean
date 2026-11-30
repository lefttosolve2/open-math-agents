import OMAStatements.S_mo_149604
import Mathlib

/-!
# MO 149604: a binomial sum weighted by regularized incomplete gamma values

AI-assisted (Claude). Credit @timlantin. Statement by @Air-crypto.
Source: MathOverflow question 149604.

Proof: (1) the antiderivative of `exp (-x) * x ^ k / k!` is
`-exp (-x) * ∑ j ≤ k, x ^ j / j!`, which gives the finite formula for `P`.
(2) The two counterexamples are numerics with `2.7 < e < 2.8`.
(3) Chernoff bounds: the truncated exponential series is compared termwise
with the series at `r * t` (lower bound) and the tail of the series with the
tail at `s * t` (upper bound).
-/

namespace OMA.P149604

open OMA.S_mo_149604 Finset

/-- Partial sum of the exponential series. -/
noncomputable def E (k : ℕ) (t : ℝ) : ℝ := ∑ j ∈ range k, t ^ j / (j.factorial : ℝ)

theorem E_succ (k : ℕ) (t : ℝ) : E (k + 1) t = E k t + t ^ k / (k.factorial : ℝ) :=
  sum_range_succ _ _

theorem hasDeriv_neg_exp (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
  (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)

theorem hasDeriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => Real.exp (-y) * E (k + 1) y)
      (-(Real.exp (-x) * x ^ k / (k.factorial : ℝ))) x := by
  induction k with
  | zero =>
    simpa [E] using hasDeriv_neg_exp x
  | succ k ih =>
    have h1 := hasDeriv_neg_exp x
    have h2 : HasDerivAt (fun y : ℝ => y ^ (k + 1) / ((k + 1).factorial : ℝ))
        (((k + 1 : ℕ) : ℝ) * x ^ k / ((k + 1).factorial : ℝ)) x := by
      simpa using (hasDerivAt_pow (k + 1) x).div_const ((k + 1).factorial : ℝ)
    have h3 := ih.add (h1.mul h2)
    have hfun : (fun y : ℝ => Real.exp (-y) * E (k + 1 + 1) y) =
        ((fun y => Real.exp (-y) * E (k + 1) y) +
          (fun y => Real.exp (-y)) * fun y => y ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      funext y
      simp only [Pi.add_apply, Pi.mul_apply]
      rw [E_succ (k + 1)]
      ring
    rw [hfun]
    refine h3.congr_deriv ?_
    · have hf : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        push_cast [Nat.factorial_succ]; ring
      have hk : (k.factorial : ℝ) ≠ 0 := by positivity
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      rw [hf]
      push_cast
      field_simp
      ring

theorem integral_eq (k : ℕ) (t : ℝ) :
    ∫ x in (0 : ℝ)..t, Real.exp (-x) * x ^ k =
      (k.factorial : ℝ) * (1 - Real.exp (-t) * E (k + 1) t) := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun y => -(k.factorial : ℝ) * (Real.exp (-y) * E (k + 1) y))
        (Real.exp (-x) * x ^ k) x := by
    intro x _
    have h := (hasDeriv k x).const_mul (-(k.factorial : ℝ))
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    refine h.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h0 : E (k + 1) 0 = 1 := by simp [E, sum_range_succ']
  rw [h0]
  simp
  ring

theorem P_eq (k : ℕ) (t : ℝ) : P k t = 1 - Real.exp (-t) * E k t := by
  cases k with
  | zero => simp [P, E]
  | succ k =>
    have hg : Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) := Real.Gamma_nat_eq_factorial k
    simp only [P]
    rw [integral_eq, hg]
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp

theorem E_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ E k t :=
  sum_nonneg (fun j _ => by positivity)

theorem E_le_exp (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : E k t ≤ Real.exp t :=
  Real.sum_le_exp_of_nonneg ht k

theorem exp_neg_mul_exp (t : ℝ) : Real.exp (-t) * Real.exp t = 1 := by
  rw [← Real.exp_add]; simp

theorem p_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-t) * E k t := by
  have h := mul_le_mul_of_nonneg_left (E_le_exp k ht) (Real.exp_pos (-t)).le
  have h1 := exp_neg_mul_exp t
  linarith

theorem p_le_one (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 1 - Real.exp (-t) * E k t ≤ 1 := by
  have h := mul_nonneg (Real.exp_pos (-t)).le (E_nonneg k ht)
  linarith

theorem exp_shift (t u d : ℝ) :
    Real.exp (-t) * (Real.exp (u * t) / d) = Real.exp (t * (u - 1)) / d := by
  rw [← mul_div_assoc, ← Real.exp_add]
  congr 2
  ring

theorem E_le_low {k m : ℕ} (hkm : k ≤ m) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (hr1 : r ≤ 1) :
    E k t ≤ E k (r * t) / r ^ m := by
  unfold E
  rw [sum_div]
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ m := by have := mem_range.1 hj; omega
  have h1 : r ^ m ≤ r ^ j := pow_le_pow_of_le_one hr.le hr1 hj'
  have hrm : 0 < r ^ m := pow_pos hr m
  rw [le_div_iff₀ hrm, mul_pow]
  have h2 : t ^ j / (j.factorial : ℝ) * r ^ m ≤ t ^ j / (j.factorial : ℝ) * r ^ j :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  calc t ^ j / (j.factorial : ℝ) * r ^ m ≤ t ^ j / (j.factorial : ℝ) * r ^ j := h2
    _ = r ^ j * t ^ j / (j.factorial : ℝ) := by ring

theorem low_bound {k m : ℕ} (hkm : k ≤ m) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (hr1 : r ≤ 1) :
    Real.exp (-t) * E k t ≤ Real.exp (t * (r - 1)) / r ^ m := by
  have h1 := E_le_low hkm ht hr hr1
  have h2 : E k (r * t) ≤ Real.exp (r * t) := E_le_exp k (by positivity)
  have hrm : 0 < r ^ m := pow_pos hr m
  have h3 : E k t ≤ Real.exp (r * t) / r ^ m :=
    h1.trans ((div_le_div_iff_of_pos_right hrm).2 h2)
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-t)).le
  rw [exp_shift] at h4
  exact h4

theorem hasSum_exp (x : ℝ) : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem up_tail {k m : ℕ} (hkm : m + 1 ≤ k) {t s : ℝ} (ht : 0 ≤ t) (hs : 1 ≤ s) :
    Real.exp t - E k t ≤ Real.exp (s * t) / s ^ (m + 1) := by
  have hs0 : 0 < s := by linarith
  have h1 : HasSum (fun n : ℕ => t ^ (n + k) / ((n + k).factorial : ℝ)) (Real.exp t - E k t) :=
    (hasSum_nat_add_iff' k).2 (hasSum_exp t)
  have h2 : HasSum (fun n : ℕ => (s * t) ^ (n + k) / ((n + k).factorial : ℝ))
      (Real.exp (s * t) - E k (s * t)) :=
    (hasSum_nat_add_iff' k).2 (hasSum_exp (s * t))
  have h3 := h2.div_const (s ^ (m + 1))
  have hsm : 0 < s ^ (m + 1) := pow_pos hs0 _
  have h4 : Real.exp t - E k t ≤ (Real.exp (s * t) - E k (s * t)) / s ^ (m + 1) := by
    refine hasSum_le (fun n => ?_) h1 h3
    have hp : s ^ (m + 1) ≤ s ^ (n + k) := pow_le_pow_right₀ hs (by omega)
    show t ^ (n + k) / ((n + k).factorial : ℝ) ≤
      (s * t) ^ (n + k) / ((n + k).factorial : ℝ) / s ^ (m + 1)
    rw [le_div_iff₀ hsm, mul_pow]
    have h5 : t ^ (n + k) / ((n + k).factorial : ℝ) * s ^ (m + 1) ≤
        t ^ (n + k) / ((n + k).factorial : ℝ) * s ^ (n + k) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    calc t ^ (n + k) / ((n + k).factorial : ℝ) * s ^ (m + 1)
        ≤ t ^ (n + k) / ((n + k).factorial : ℝ) * s ^ (n + k) := h5
      _ = s ^ (n + k) * t ^ (n + k) / ((n + k).factorial : ℝ) := by ring
  have h6 : (Real.exp (s * t) - E k (s * t)) / s ^ (m + 1) ≤ Real.exp (s * t) / s ^ (m + 1) := by
    have h7 := E_nonneg k (show 0 ≤ s * t by positivity)
    exact (div_le_div_iff_of_pos_right hsm).2 (by linarith)
  exact h4.trans h6

theorem up_bound {k m : ℕ} (hkm : m + 1 ≤ k) {t s : ℝ} (ht : 0 ≤ t) (hs : 1 ≤ s) :
    1 - Real.exp (-t) * E k t ≤ Real.exp (t * (s - 1)) / s ^ (m + 1) := by
  have h := mul_le_mul_of_nonneg_left (up_tail hkm ht hs) (Real.exp_pos (-t)).le
  rw [mul_sub, exp_neg_mul_exp, exp_shift] at h
  exact h

theorem part1 (n : ℕ) (a t : ℝ) :
    S n a t = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a ^ k *
        (1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) := by
  simp only [S, P_eq, E]

theorem part2 : S 2 1 1 < binomCut 2 1 1 ∧ binomCut 2 1 10 < S 2 10 1 := by
  have hf : (Finset.range (2 + 1)).filter (fun k => k ≤ 1) = {0, 1} := by decide
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hinv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hpos := Real.exp_pos 1
  have hx : (Real.exp 1)⁻¹ * Real.exp 1 = 1 := inv_mul_cancel₀ hpos.ne'
  have hxpos : 0 < (Real.exp 1)⁻¹ := inv_pos.2 hpos
  have hlo : (0.3 : ℝ) < (Real.exp 1)⁻¹ := by
    nlinarith [mul_pos hxpos (show (0 : ℝ) < 2.8 - Real.exp 1 by linarith)]
  have hhi : (Real.exp 1)⁻¹ < (0.4 : ℝ) := by
    nlinarith [mul_pos hxpos (show (0 : ℝ) < Real.exp 1 - 2.7 by linarith)]
  have c0 : Nat.choose 2 0 = 1 := rfl
  have c1 : Nat.choose 2 1 = 2 := rfl
  have c2 : Nat.choose 2 2 = 1 := rfl
  have f0 : Nat.factorial 0 = 1 := rfl
  have f1 : Nat.factorial 1 = 1 := rfl
  have hS : ∀ a : ℝ, S 2 a 1 =
      1 + 2 * a * (1 - (Real.exp 1)⁻¹) + a ^ 2 * (1 - 2 * (Real.exp 1)⁻¹) := by
    intro a
    simp only [S, P_eq, E, hinv, Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2,
      f0, f1]
    push_cast
    ring
  have hB : ∀ a : ℝ, binomCut 2 1 a = 1 + 2 * a := by
    intro a
    unfold binomCut
    rw [hf, Finset.sum_pair (by decide)]
    simp only [c0, c1]
    push_cast
    ring
  constructor
  · rw [hS, hB]; linarith
  · rw [hS, hB]; linarith

theorem part3 (n m : ℕ) (a t r s : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hr : 0 < r) (hr1 : r ≤ 1)
    (hs : 1 ≤ s) :
    (1 - Real.exp (t * (r - 1)) / r ^ m) * binomCut n m a ≤ S n a t ∧
      S n a t ≤ binomCut n m a + Real.exp (t * (s - 1)) / s ^ (m + 1) *
        ((1 + a) ^ n - binomCut n m a) := by
  have hc : ∀ k, 0 ≤ (n.choose k : ℝ) * a ^ k := fun k => by positivity
  have hsplit : ∀ f : ℕ → ℝ, ∑ k ∈ range (n + 1), f k =
      ∑ k ∈ (range (n + 1)).filter (fun k => k ≤ m), f k +
        ∑ k ∈ (range (n + 1)).filter (fun k => ¬ k ≤ m), f k :=
    fun f => (sum_filter_add_sum_filter_not _ _ _).symm
  have hbin : (1 + a) ^ n = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * a ^ k := by
    rw [add_comm, add_pow]
    apply sum_congr rfl
    intro k _
    simp
    ring
  have hS : S n a t =
      ∑ k ∈ (range (n + 1)).filter (fun k => k ≤ m), (n.choose k : ℝ) * a ^ k * P k t +
        ∑ k ∈ (range (n + 1)).filter (fun k => ¬ k ≤ m), (n.choose k : ℝ) * a ^ k * P k t :=
    hsplit _
  have hB : (1 + a) ^ n = binomCut n m a +
      ∑ k ∈ (range (n + 1)).filter (fun k => ¬ k ≤ m), (n.choose k : ℝ) * a ^ k := by
    rw [hbin]; exact hsplit _
  have hA1 : (1 - Real.exp (t * (r - 1)) / r ^ m) * binomCut n m a ≤
      ∑ k ∈ (range (n + 1)).filter (fun k => k ≤ m), (n.choose k : ℝ) * a ^ k * P k t := by
    unfold binomCut
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    have hkm : k ≤ m := (mem_filter.1 hk).2
    have h := low_bound hkm ht.le hr hr1
    rw [P_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (hc k)
  have hA2 : ∑ k ∈ (range (n + 1)).filter (fun k => k ≤ m), (n.choose k : ℝ) * a ^ k * P k t ≤
      binomCut n m a := by
    unfold binomCut
    apply sum_le_sum
    intro k _
    rw [P_eq]
    exact mul_le_of_le_one_right (hc k) (p_le_one k ht.le)
  have hB1 : 0 ≤
      ∑ k ∈ (range (n + 1)).filter (fun k => ¬ k ≤ m), (n.choose k : ℝ) * a ^ k * P k t :=
    sum_nonneg (fun k _ => mul_nonneg (hc k) (by rw [P_eq]; exact p_nonneg k ht.le))
  have hB2 : ∑ k ∈ (range (n + 1)).filter (fun k => ¬ k ≤ m), (n.choose k : ℝ) * a ^ k * P k t ≤
      Real.exp (t * (s - 1)) / s ^ (m + 1) *
        ∑ k ∈ (range (n + 1)).filter (fun k => ¬ k ≤ m), (n.choose k : ℝ) * a ^ k := by
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    have hkm : m + 1 ≤ k := by have := (mem_filter.1 hk).2; omega
    rw [P_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right (up_bound hkm ht.le hs) (hc k)
  constructor
  · linarith
  · rw [hB, add_sub_cancel_left]
    linarith

end OMA.P149604

theorem OMA.solution : type_of% @OMA.S_mo_149604.main :=
  ⟨fun n a t _ => OMA.P149604.part1 n a t, OMA.P149604.part2,
    fun n m a t r s ha ht hr hr1 hs => OMA.P149604.part3 n m a t r s ha ht hr hr1 hs⟩
