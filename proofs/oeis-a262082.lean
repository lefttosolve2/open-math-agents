import OMAStatements.S_oeis_a262082

-- Problem: A262082 Schulte coefficient formulas via a power recursion and Q = (1+t)^3 - 2t(1+t)
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a262082.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.RingTheory.PowerSeries.Derivative

namespace A262082

open PowerSeries

noncomputable abbrev Q : PowerSeries ℚ := 1 + X + X ^ 2 + X ^ 3

theorem p_step (n : ℕ) (P : PowerSeries ℚ)
    (hp : P = 1 + X * P ^ n + X ^ 2 * P ^ (2 * n) + X ^ 3 * P ^ (3 * n))
    (m k : ℕ) :
    coeff k (P ^ (m + 1)) =
      ∑ j ∈ Finset.range 4, coeff k (X ^ j * P ^ (m + n * j)) := by
  have he : P ^ (m + 1) = ∑ j ∈ Finset.range 4, X ^ j * P ^ (m + n * j) := by
    calc
      P ^ (m + 1) = P ^ m * (1 + X * P ^ n + X ^ 2 * P ^ (2 * n) + X ^ 3 * P ^ (3 * n)) :=
        (pow_succ P m).trans (congrArg (P ^ m * ·) hp)
      _ = _ := by
        simp [Finset.sum_range_succ, pow_add, Nat.mul_comm n]
        ring
  rw [he, map_sum]

theorem q_step (s k : ℕ) :
    coeff k (Q ^ (s + 1)) = ∑ j ∈ Finset.range 4, coeff k (X ^ j * Q ^ s) := by
  have he : Q ^ (s + 1) = ∑ j ∈ Finset.range 4, X ^ j * Q ^ s := by
    rw [pow_succ]
    simp [Finset.sum_range_succ]
    unfold Q
    ring
  rw [he, map_sum]

theorem coeff_euler (f : PowerSeries ℚ) (k : ℕ) :
    coeff k (X * derivative ℚ f) = (k : ℚ) * coeff k f := by
  cases k with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    rw [← pow_one (X : PowerSeries ℚ), coeff_X_pow_mul, coeff_derivative]
    push_cast
    ring

theorem weighted_step (s k : ℕ) :
    (k : ℚ) * coeff k (Q ^ (s + 1)) =
      ((s + 1 : ℕ) : ℚ) * ∑ j ∈ Finset.range 4, (j : ℚ) * coeff k (X ^ j * Q ^ s) := by
  have der : derivative ℚ Q = 1 + 2 * X + 3 * X ^ 2 := by
    simp [Q]
  have he : X * derivative ℚ (Q ^ (s + 1)) =
      (s + 1) • (X * Q ^ s + 2 • (X ^ 2 * Q ^ s) + 3 • (X ^ 3 * Q ^ s)) := by
    rw [derivative_pow, der]
    simp [nsmul_eq_mul]
    ring
  rw [← coeff_euler, he]
  simp only [map_nsmul, map_add]
  simp [Finset.sum_range_succ, nsmul_eq_mul]
  ring

theorem scaled (n : ℕ) (hn : 0 < n) (P : PowerSeries ℚ)
    (hp : P = 1 + X * P ^ n + X ^ 2 * P ^ (2 * n) + X ^ 3 * P ^ (3 * n))
    (s : ℕ) : ∀ k m : ℕ, n * k + m = s →
      (s : ℚ) * coeff k (P ^ m) = (m : ℚ) * coeff k (Q ^ s) := by
  have hc : constantCoeff P = 1 := by
    simpa using congrArg (constantCoeff (R := ℚ)) hp
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro k m hs
    subst s
    by_cases hk : k = 0
    · subst k
      simp [Q, coeff_zero_eq_constantCoeff_apply, hc]
    cases m with
    | zero =>
      simp [coeff_one, hk]
    | succ m =>
      let t := n * k + m
      have ht : 0 < t := by
        dsimp [t]
        have := Nat.mul_pos hn (Nat.pos_of_ne_zero hk)
        omega
      change ((t + 1 : ℕ) : ℚ) * coeff k (P ^ (m + 1)) = ((m + 1 : ℕ) : ℚ) * coeff k (Q ^ (t + 1))
      have hj (j : ℕ) :
          (t : ℚ) * coeff k (X ^ j * P ^ (m + n * j)) =
          ((m : ℚ) + n * j) * coeff k (X ^ j * Q ^ t) := by
        simp only [coeff_X_pow_mul']
        split_ifs with hle
        · have he : n * (k - j) + (m + n * j) = t := by
            dsimp [t]
            have hij := congrArg (n * ·) (Nat.sub_add_cancel hle)
            rw [Nat.mul_add] at hij
            omega
          simpa using ih t (by dsimp [t]; omega) (k - j) (m + n * j) he
        · simp
      let w := ∑ j ∈ Finset.range 4, (j : ℚ) * coeff k (X ^ j * Q ^ t)
      have ha : (t : ℚ) * coeff k (P ^ (m + 1)) =
          (m : ℚ) * coeff k (Q ^ (t + 1)) + (n : ℚ) * w := by
        rw [p_step n P hp, q_step]
        dsimp [w]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [hj]
        ring
      have hw : (k : ℚ) * coeff k (Q ^ (t + 1)) = ((t : ℚ) + 1) * w := by
        simpa [w] using weighted_step t k
      have hcast : (t : ℚ) = (n : ℚ) * k + m := by simp [t]
      have htq : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
      push_cast
      apply mul_left_cancel₀ htq
      linear_combination ((t : ℚ) + 1) * ha - (n : ℚ) * hw -
        coeff k (Q ^ (t + 1)) * hcast

end A262082

namespace A262082

open Polynomial

private theorem coeff_q_poly_pow (h k : ℕ) :
    ((1 + X + X ^ 2 + X ^ 3 : Polynomial ℚ) ^ h).coeff k =
      ∑ j ∈ Finset.range (k + 1), (-2 : ℚ) ^ j * (h.choose j : ℚ) *
        ((3 * h - 2 * j).choose (k - j) : ℚ) := by
  let f (j : ℕ) := (-2 : ℚ) ^ j * (h.choose j : ℚ) *
    ((3 * h - 2 * j).choose (k - j) : ℚ)
  have form : (1 + X + X ^ 2 + X ^ 3 : Polynomial ℚ) =
      C (-2) * X * (1 + X) + (1 + X) ^ 3 := by
    rw [map_neg, C_ofNat]
    ring
  rw [form, add_pow, finsetSum_coeff]
  trans ∑ j ∈ Finset.range (h + 1), if j ≤ k then f j else 0
  · apply Finset.sum_congr rfl
    intro j hj
    have hjh : j ≤ h := by simpa using hj
    have expo : j + 3 * (h - j) = 3 * h - 2 * j := by omega
    have term : (C (-2) * X * (1 + X) : Polynomial ℚ) ^ j *
        ((1 + X) ^ 3) ^ (h - j) * (h.choose j : Polynomial ℚ) =
        C ((-2 : ℚ) ^ j * (h.choose j : ℚ)) *
        (X ^ j * (1 + X) ^ (3 * h - 2 * j)) := by
      rw [← expo, pow_add, pow_mul, map_mul, map_pow, C_eq_natCast, mul_pow, mul_pow]
      ring
    rw [term, coeff_C_mul, coeff_X_pow_mul', coeff_one_add_X_pow]
    split <;> simp_all [f]
  · trans ∑ j ∈ Finset.range (min h k + 1), if j ≤ k then f j else 0
    · symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j hj hn
      simp only [Finset.mem_range] at hj hn
      simp [show ¬ j ≤ k by omega]
    trans ∑ j ∈ Finset.range (min h k + 1), f j
    · apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_range] at hj
      simp [show j ≤ k by omega]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hn
    simp only [Finset.mem_range] at hj hn
    simp [f, Nat.choose_eq_zero_of_lt (show h < j by omega)]

theorem coeff_q_pow (h k : ℕ) :
    PowerSeries.coeff k ((1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 :
      PowerSeries ℚ) ^ h) = ∑ j ∈ Finset.range (k + 1), (-2 : ℚ) ^ j *
        (h.choose j : ℚ) * ((3 * h - 2 * j).choose (k - j) : ℚ) := by
  have hcoe := Polynomial.coeff_coe ((1 + X + X ^ 2 + X ^ 3 : Polynomial ℚ) ^ h) k
  simpa only [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
    using hcoe.trans (coeff_q_poly_pow h k)

end A262082

namespace A262082

open PowerSeries

theorem formula (n : ℕ) (P : PowerSeries ℚ)
    (hp : P = 1 + X * P ^ n + X ^ 2 * P ^ (2 * n) + X ^ 3 * P ^ (3 * n))
    (m : ℕ) (hm : 0 < m) (k : ℕ) :
    coeff k (P ^ m) = OMA.S_oeis_a262082.B m n k := by
  have hs : ((n * k + m : ℕ) : ℚ) * coeff k (P ^ m) =
      (m : ℚ) * coeff k (Q ^ (n * k + m)) := by
    by_cases hn : n = 0
    · subst n
      have hq : P = Q := by simpa [Q] using hp
      simp [hq]
    · exact scaled n (Nat.pos_of_ne_zero hn) P hp _ k m rfl
  have hd : ((n * k + m : ℕ) : ℚ) ≠ 0 := by positivity
  calc
    coeff k (P ^ m) = (m : ℚ) / ((n * k + m : ℕ) : ℚ) * coeff k (Q ^ (n * k + m)) := by
      rw [div_mul_eq_mul_div, eq_div_iff hd, mul_comm]
      exact hs
    _ = _ := by
      unfold OMA.S_oeis_a262082.B
      rw [coeff_q_pow, show 3 * (n * k + m) = 3 * n * k + 3 * m by ring]
      simp only [Nat.cast_add, Nat.cast_mul]

end A262082

theorem OMA.solution : type_of% @OMA.S_oeis_a262082.main := by
  intro n P hp
  constructor
  · intro k
    simpa [OMA.S_oeis_a262082.B] using A262082.formula n P hp 1 (by decide) k
  · intro _ m hm k
    exact A262082.formula n P hp m hm k
