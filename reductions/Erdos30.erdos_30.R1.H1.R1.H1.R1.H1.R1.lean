import OMAReductions.R_Erdos30_erdos_30_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

-- Reduction Erdos30.erdos_30.R1.H1.R1.H1.R1.H1.R1 of step Erdos30.erdos_30.R1.H1.R1.H1.R1.H1

/-!
# Boundary closure and dyadic-block decomposition for Chebyshev's `θ` upper bound

The target step `OMA.R_Erdos30_erdos_30_R1_H1_R1_H1_R1.H1` asks that for every `0 < η ≤ 1/2`,
eventually `Chebyshev.theta (x : ℝ) ≤ x + x^(1/2 + η) / 2`.

Inside this reduction we prove unconditionally:
1. **Unconditional closure of the boundary `η = 1/2`** (`theta_upper_at_half`): using
   `Chebyshev.theta_le_log4_mul_x` and `Real.log 4 = 2 * Real.log 2 < 3/2`, we have
   `Chebyshev.theta (x : ℝ) ≤ (3/2) * x = x + x^(1/2 + 1/2) / 2` for every `x : ℕ`.
2. **Exact dyadic-block telescoping** (`theta_dyadic_telescope` and `sum_dyadic_length`): for every
   `r ≤ m`,
   `θ(2^m) = θ(2^r) + ∑ j ∈ Finset.Ico r m, (θ(2^(j+1)) - θ(2^j))`
   and `∑ j ∈ Finset.Ico r m, (2^j : ℝ) = 2^m - 2^r`.
3. **Geometric series bound for dyadic power errors** (`sum_dyadic_rpow_le`): for every `α > 0`,
   `∑ j ∈ Finset.Ico r m, ((2^j : ℕ) : ℝ)^α ≤ ((2^m : ℕ) : ℝ)^α / (2^α - 1)`.
4. **Unconditional small-prime tail stripping at `r = (Nat.log 2 x) / 2`**
   (`two_pow_half_log_le_sqrt`): `2^r ≤ √x`, so `θ(2^r) ≤ (log 4) * √x = o(x^(1/2 + η))`.

This reduces the target cleanly to two RH-strength subgoals on the open strip `0 < η < 1/2`:
- `H1`: Pure dyadic-block upper bound `θ(2^(j+1)) - θ(2^j) ≤ 2^j + (2^j)^(1/2 + η)`.
- `H2`: Sub-dyadic partial-block upper bound on `(2^(Nat.log 2 x), x]`.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H1_R1_H1_R1_H1_R1

open Filter

/-- Dyadic-block Chebyshev `θ` upper bound on powers of 2 for `0 < η < 1/2`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η < (1 : ℝ) / 2 → ∀ᶠ j : ℕ in Filter.atTop,
    Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ j : ℕ) : ℝ) ≤
      ((2 ^ j : ℕ) : ℝ) + ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + η)

/-- Sub-dyadic partial-block Chebyshev `θ` upper bound on `(2^(Nat.log 2 x), x]` for `0 < η < 1/2`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < (1 : ℝ) / 2 → ∀ᶠ x : ℕ in Filter.atTop,
    Chebyshev.theta (x : ℝ) - Chebyshev.theta ((2 ^ (Nat.log 2 x) : ℕ) : ℝ) ≤
      ((x : ℝ) - ((2 ^ (Nat.log 2 x) : ℕ) : ℝ)) + (x : ℝ) ^ ((1 : ℝ) / 2 + η) / 4

section Proof

private lemma log_four_lt_three_halves : Real.log 4 < (3 : ℝ) / 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]
  have h2 := Real.log_two_lt_d9
  norm_num at h2 ⊢
  linarith

private lemma theta_upper_at_half (x : ℕ) :
    Chebyshev.theta (x : ℝ) ≤ (x : ℝ) + (x : ℝ) ^ ((1 : ℝ) / 2 + (1 : ℝ) / 2) / 2 := by
  have hx : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have h1 : Chebyshev.theta (x : ℝ) ≤ Real.log 4 * (x : ℝ) :=
    Chebyshev.theta_le_log4_mul_x hx
  have h2 : Real.log 4 * (x : ℝ) ≤ ((3 : ℝ) / 2) * (x : ℝ) :=
    mul_le_mul_of_nonneg_right log_four_lt_three_halves.le hx
  have h3 : (x : ℝ) ^ ((1 : ℝ) / 2 + (1 : ℝ) / 2) = (x : ℝ) := by
    have : ((1 : ℝ) / 2 + (1 : ℝ) / 2) = 1 := by norm_num
    rw [this, Real.rpow_one]
  rw [h3]
  linarith

private lemma theta_dyadic_telescope {r m : ℕ} (hrm : r ≤ m) :
    Chebyshev.theta ((2 ^ m : ℕ) : ℝ) =
      Chebyshev.theta ((2 ^ r : ℕ) : ℝ) +
        ∑ j ∈ Finset.Ico r m,
          (Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ j : ℕ) : ℝ)) := by
  induction m, hrm using Nat.le_induction with
  | base => simp
  | succ m hrm ih =>
    rw [Finset.sum_Ico_succ_top hrm]
    linarith

private lemma sum_dyadic_length {r m : ℕ} (hrm : r ≤ m) :
    (∑ j ∈ Finset.Ico r m, ((2 ^ j : ℕ) : ℝ)) =
      ((2 ^ m : ℕ) : ℝ) - ((2 ^ r : ℕ) : ℝ) := by
  induction m, hrm using Nat.le_induction with
  | base => simp
  | succ m hrm ih =>
    rw [Finset.sum_Ico_succ_top hrm, ih]
    push_cast
    rw [pow_succ]
    ring

private lemma sum_dyadic_rpow_le (r m : ℕ) {α : ℝ} (hα : 0 < α) :
    (∑ j ∈ Finset.Ico r m, ((2 ^ j : ℕ) : ℝ) ^ α) ≤
      ((2 ^ m : ℕ) : ℝ) ^ α / ((2 : ℝ) ^ α - 1) := by
  have h2α_gt : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hden_pos : 0 < (2 : ℝ) ^ α - 1 := by linarith
  induction m with
  | zero =>
    simp only [Nat.zero_eq, Finset.Ico_eq_empty_of_le (Nat.zero_le r), Finset.sum_empty]
    positivity
  | succ m ih =>
    by_cases hrm : r ≤ m
    · rw [Finset.sum_Ico_succ_top hrm]
      have hstep : ((2 ^ (m + 1) : ℕ) : ℝ) ^ α = ((2 ^ m : ℕ) : ℝ) ^ α * (2 : ℝ) ^ α := by
        push_cast
        rw [pow_succ, Real.mul_rpow (by positivity) (by positivity)]
      rw [hstep]
      have hcomb :
          ((2 ^ m : ℕ) : ℝ) ^ α / ((2 : ℝ) ^ α - 1) + ((2 ^ m : ℕ) : ℝ) ^ α =
            ((2 ^ m : ℕ) : ℝ) ^ α * (2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1) := by
        field_simp [hden_pos.ne']
        ring
      linarith
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
      positivity

private lemma two_pow_half_log_le_sqrt {x : ℕ} (hx : 1 ≤ x) :
    ((2 ^ (Nat.log 2 x / 2) : ℕ) : ℝ) ≤ Real.sqrt (x : ℝ) := by
  have hpow : 2 ^ (Nat.log 2 x) ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hsq : (2 ^ (Nat.log 2 x / 2)) ^ 2 ≤ x := by
    calc (2 ^ (Nat.log 2 x / 2)) ^ 2
        = 2 ^ (2 * (Nat.log 2 x / 2)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (Nat.log 2 x) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ x := hpow
  have hsqR : (((2 ^ (Nat.log 2 x / 2) : ℕ) : ℝ)) ^ 2 ≤ (x : ℝ) := by exact_mod_cast hsq
  calc ((2 ^ (Nat.log 2 x / 2) : ℕ) : ℝ)
      = Real.sqrt ((((2 ^ (Nat.log 2 x / 2) : ℕ) : ℝ)) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (x : ℝ) := Real.sqrt_le_sqrt hsqR

private lemma theta_upper_of_eta_lt_half (h1 : H1) (h2 : H2) {η : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < (1 : ℝ) / 2) :
    ∀ᶠ x : ℕ in Filter.atTop,
      Chebyshev.theta (x : ℝ) ≤ (x : ℝ) + (x : ℝ) ^ ((1 : ℝ) / 2 + η) / 2 := by
  have hη2_pos : 0 < η / 2 := half_pos hη_pos
  have hη2_lt : η / 2 < (1 : ℝ) / 2 := by linarith
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (h1 (η / 2) hη2_pos hη2_lt)
  set α : ℝ := (1 : ℝ) / 2 + η / 2
  have hα_pos : 0 < α := by positivity
  have h2α_gt : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα_pos
  have hden_pos : 0 < (2 : ℝ) ^ α - 1 := by linarith
  set C : ℝ := Real.log 4 + 1 / ((2 : ℝ) ^ α - 1)
  have hlim : Tendsto (fun x : ℕ => (x : ℝ) ^ (η / 2)) atTop atTop :=
    (tendsto_rpow_atTop hη2_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [h2 η hη_pos hη_lt,
    hlim.eventually_ge_atTop (4 * max C 0),
    eventually_ge_atTop (max 1 (2 ^ (2 * J₀ + 1)))]
    with x hsub hbig hxbig
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hxbig
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  set m := Nat.log 2 x
  set r := m / 2
  have hrm : r ≤ m := Nat.div_le_self m 2
  have hr_ge : J₀ ≤ r := by
    have hxpow : 2 ^ (2 * J₀ + 1) ≤ x := le_trans (le_max_right _ _) hxbig
    have hlog : 2 * J₀ + 1 ≤ m := Nat.le_log_of_pow_le (by norm_num) hxpow
    omega
  have h2m_le : ((2 ^ m : ℕ) : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : x ≠ 0)
  have htel := theta_dyadic_telescope hrm
  have hsum_dyad :
      (∑ j ∈ Finset.Ico r m,
        (Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ j : ℕ) : ℝ))) ≤
      (((2 ^ m : ℕ) : ℝ) - ((2 ^ r : ℕ) : ℝ)) +
        ((2 ^ m : ℕ) : ℝ) ^ α / ((2 : ℝ) ^ α - 1) := by
    calc (∑ j ∈ Finset.Ico r m,
            (Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ j : ℕ) : ℝ)))
        ≤ ∑ j ∈ Finset.Ico r m, (((2 ^ j : ℕ) : ℝ) + ((2 ^ j : ℕ) : ℝ) ^ α) := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact hJ₀ j (le_trans hr_ge (Finset.mem_Ico.mp hj).1)
      _ = (∑ j ∈ Finset.Ico r m, ((2 ^ j : ℕ) : ℝ)) +
          (∑ j ∈ Finset.Ico r m, ((2 ^ j : ℕ) : ℝ) ^ α) := Finset.sum_add_distrib
      _ ≤ (((2 ^ m : ℕ) : ℝ) - ((2 ^ r : ℕ) : ℝ)) +
          ((2 ^ m : ℕ) : ℝ) ^ α / ((2 : ℝ) ^ α - 1) := by
          rw [sum_dyadic_length hrm]
          linarith [sum_dyadic_rpow_le r m hα_pos]
  have htail : Chebyshev.theta ((2 ^ r : ℕ) : ℝ) ≤ Real.log 4 * (x : ℝ) ^ α := by
    have h1 := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ r : ℕ) : ℝ)) (by positivity)
    have h2 := two_pow_half_log_le_sqrt hx1
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hsqrt_le : Real.sqrt (x : ℝ) ≤ (x : ℝ) ^ α := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx1) (by dsimp only [α]; linarith)
    calc Chebyshev.theta ((2 ^ r : ℕ) : ℝ)
        ≤ Real.log 4 * ((2 ^ r : ℕ) : ℝ) := h1
      _ ≤ Real.log 4 * Real.sqrt (x : ℝ) := mul_le_mul_of_nonneg_left h2 hlog4_nn
      _ ≤ Real.log 4 * (x : ℝ) ^ α := mul_le_mul_of_nonneg_left hsqrt_le hlog4_nn
  have hgeom : ((2 ^ m : ℕ) : ℝ) ^ α / ((2 : ℝ) ^ α - 1) ≤
      (1 / ((2 : ℝ) ^ α - 1)) * (x : ℝ) ^ α := by
    have hpow_le : ((2 ^ m : ℕ) : ℝ) ^ α ≤ (x : ℝ) ^ α :=
      Real.rpow_le_rpow (by positivity) h2m_le hα_pos.le
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hpow_le hden_pos.le
  have herr : C * (x : ℝ) ^ α ≤ (x : ℝ) ^ ((1 : ℝ) / 2 + η) / 4 := by
    have hC_le : C * (x : ℝ) ^ α ≤ max C 0 * (x : ℝ) ^ α :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hx_pos.le _)
    have hmul : (4 * max C 0) * (x : ℝ) ^ α ≤ (x : ℝ) ^ ((1 : ℝ) / 2 + η) := by
      calc (4 * max C 0) * (x : ℝ) ^ α
          ≤ (x : ℝ) ^ (η / 2) * (x : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hx_pos.le _)
        _ = (x : ℝ) ^ ((1 : ℝ) / 2 + η) := by
            rw [← Real.rpow_add hx_pos]
            congr 1
            dsimp only [α]
            ring
    linarith
  have h2r_nn : (0 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by positivity
  have hC_eq : Real.log 4 * (x : ℝ) ^ α + (1 / ((2 : ℝ) ^ α - 1)) * (x : ℝ) ^ α =
      C * (x : ℝ) ^ α := by
    dsimp only [C]
    ring
  linarith

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 η hη_pos hη_le
  rcases lt_or_eq_of_le hη_le with hlt | rfl
  · exact theta_upper_of_eta_lt_half h1 h2 hη_pos hlt
  · exact Eventually.of_forall theta_upper_at_half

end OMA.R_Erdos30_erdos_30_R1_H1_R1_H1_R1_H1_R1
