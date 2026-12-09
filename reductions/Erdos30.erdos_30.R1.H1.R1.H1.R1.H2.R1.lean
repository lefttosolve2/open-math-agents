import OMAReductions.R_Erdos30_erdos_30_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.Chebyshev

-- Reduction Erdos30.erdos_30.R1.H1.R1.H1.R1.H2.R1 of step Erdos30.erdos_30.R1.H1.R1.H1.R1.H2

/-!
# Boundary closure and dyadic-block decomposition for Chebyshev's `θ` lower bound

The target step `OMA.R_Erdos30_erdos_30_R1_H1_R1_H1_R1.H2` asks that for every `0 < η ≤ 1/2`,
eventually `x - x^(1/2 + η) ≤ Chebyshev.theta (x : ℝ)`.

Inside this reduction we prove unconditionally:
1. **Unconditional closure of the boundary `η = 1/2`** (`theta_lower_at_half`):
   `x - x^(1/2 + 1/2) = 0 ≤ Chebyshev.theta (x : ℝ)` for every `x : ℕ` by `Chebyshev.theta_nonneg`.
2. **Exact dyadic-block telescoping** (`theta_dyadic_telescope` and `sum_dyadic_length`): for every
   `r ≤ m`,
   `θ(2^m) = θ(2^r) + ∑ j ∈ Finset.Ico r m, (θ(2^(j+1)) - θ(2^j))`
   and `∑ j ∈ Finset.Ico r m, (2^j : ℝ) = 2^m - 2^r`.
3. **Geometric series bound for dyadic power errors** (`sum_dyadic_rpow_le`): for every `α > 0`,
   `∑ j ∈ Finset.Ico r m, ((2^j : ℕ) : ℝ)^α ≤ ((2^m : ℕ) : ℝ)^α / (2^α - 1)`.
4. **Unconditional small-prime tail bound at `r = (Nat.log 2 x) / 2`**
   (`two_pow_half_log_le_sqrt`): `0 ≤ θ(2^r)` and `2^r ≤ √x = o(x^(1/2 + η))`.

This reduces the target cleanly to two RH-strength subgoals on the open strip `0 < η < 1/2`:
- `H1`: Pure dyadic-block lower bound `2^j - (2^j)^(1/2 + η) ≤ θ(2^(j+1)) - θ(2^j)`.
- `H2`: Sub-dyadic partial-block lower bound on `(2^(Nat.log 2 x), x]`.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H1_R1_H1_R1_H2_R1

open Filter

/-- Dyadic-block Chebyshev `θ` lower bound on powers of 2 for `0 < η < 1/2`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η < (1 : ℝ) / 2 → ∀ᶠ j : ℕ in Filter.atTop,
    ((2 ^ j : ℕ) : ℝ) - ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + η) ≤
      Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ j : ℕ) : ℝ)

/-- Sub-dyadic partial-block Chebyshev `θ` lower bound on `(2^(Nat.log 2 x), x]` for `0 < η < 1/2`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < (1 : ℝ) / 2 → ∀ᶠ x : ℕ in Filter.atTop,
    ((x : ℝ) - ((2 ^ (Nat.log 2 x) : ℕ) : ℝ)) - (x : ℝ) ^ ((1 : ℝ) / 2 + η) / 2 ≤
      Chebyshev.theta (x : ℝ) - Chebyshev.theta ((2 ^ (Nat.log 2 x) : ℕ) : ℝ)

section Proof

private lemma theta_lower_at_half (x : ℕ) :
    (x : ℝ) - (x : ℝ) ^ ((1 : ℝ) / 2 + (1 : ℝ) / 2) ≤ Chebyshev.theta (x : ℝ) := by
  have h1 : (x : ℝ) ^ ((1 : ℝ) / 2 + (1 : ℝ) / 2) = (x : ℝ) := by
    have : ((1 : ℝ) / 2 + (1 : ℝ) / 2) = 1 := by norm_num
    rw [this, Real.rpow_one]
  rw [h1, sub_self]
  exact Chebyshev.theta_nonneg (x : ℝ)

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

private lemma theta_lower_of_eta_lt_half (h1 : H1) (h2 : H2) {η : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < (1 : ℝ) / 2) :
    ∀ᶠ x : ℕ in Filter.atTop,
      (x : ℝ) - (x : ℝ) ^ ((1 : ℝ) / 2 + η) ≤ Chebyshev.theta (x : ℝ) := by
  have hη2_pos : 0 < η / 2 := half_pos hη_pos
  have hη2_lt : η / 2 < (1 : ℝ) / 2 := by linarith
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (h1 (η / 2) hη2_pos hη2_lt)
  set α : ℝ := (1 : ℝ) / 2 + η / 2
  have hα_pos : 0 < α := by positivity
  have h2α_gt : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα_pos
  have hden_pos : 0 < (2 : ℝ) ^ α - 1 := by linarith
  set C : ℝ := 1 + 1 / ((2 : ℝ) ^ α - 1)
  have hlim : Tendsto (fun x : ℕ => (x : ℝ) ^ (η / 2)) atTop atTop :=
    (tendsto_rpow_atTop hη2_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [h2 η hη_pos hη_lt,
    hlim.eventually_ge_atTop (2 * max C 0),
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
      (((2 ^ m : ℕ) : ℝ) - ((2 ^ r : ℕ) : ℝ)) -
        ((2 ^ m : ℕ) : ℝ) ^ α / ((2 : ℝ) ^ α - 1) ≤
      ∑ j ∈ Finset.Ico r m,
        (Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ j : ℕ) : ℝ)) := by
    calc (((2 ^ m : ℕ) : ℝ) - ((2 ^ r : ℕ) : ℝ)) -
            ((2 ^ m : ℕ) : ℝ) ^ α / ((2 : ℝ) ^ α - 1)
        ≤ (∑ j ∈ Finset.Ico r m, ((2 ^ j : ℕ) : ℝ)) -
          (∑ j ∈ Finset.Ico r m, ((2 ^ j : ℕ) : ℝ) ^ α) := by
          rw [sum_dyadic_length hrm]
          linarith [sum_dyadic_rpow_le r m hα_pos]
      _ = ∑ j ∈ Finset.Ico r m, (((2 ^ j : ℕ) : ℝ) - ((2 ^ j : ℕ) : ℝ) ^ α) :=
          (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ j ∈ Finset.Ico r m,
            (Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ j : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact hJ₀ j (le_trans hr_ge (Finset.mem_Ico.mp hj).1)
  have h2r_le : ((2 ^ r : ℕ) : ℝ) ≤ (x : ℝ) ^ α := by
    have hsqrt_le : Real.sqrt (x : ℝ) ≤ (x : ℝ) ^ α := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx1) (by dsimp only [α]; linarith)
    exact (two_pow_half_log_le_sqrt hx1).trans hsqrt_le
  have hgeom : ((2 ^ m : ℕ) : ℝ) ^ α / ((2 : ℝ) ^ α - 1) ≤
      (1 / ((2 : ℝ) ^ α - 1)) * (x : ℝ) ^ α := by
    have hpow_le : ((2 ^ m : ℕ) : ℝ) ^ α ≤ (x : ℝ) ^ α :=
      Real.rpow_le_rpow (by positivity) h2m_le hα_pos.le
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hpow_le hden_pos.le
  have herr : C * (x : ℝ) ^ α ≤ (x : ℝ) ^ ((1 : ℝ) / 2 + η) / 2 := by
    have hC_le : C * (x : ℝ) ^ α ≤ max C 0 * (x : ℝ) ^ α :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hx_pos.le _)
    have hmul : (2 * max C 0) * (x : ℝ) ^ α ≤ (x : ℝ) ^ ((1 : ℝ) / 2 + η) := by
      calc (2 * max C 0) * (x : ℝ) ^ α
          ≤ (x : ℝ) ^ (η / 2) * (x : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hx_pos.le _)
        _ = (x : ℝ) ^ ((1 : ℝ) / 2 + η) := by
            rw [← Real.rpow_add hx_pos]
            congr 1
            dsimp only [α]
            ring
    linarith
  have htheta_r_nn : 0 ≤ Chebyshev.theta ((2 ^ r : ℕ) : ℝ) := Chebyshev.theta_nonneg _
  have hC_eq : (x : ℝ) ^ α + (1 / ((2 : ℝ) ^ α - 1)) * (x : ℝ) ^ α = C * (x : ℝ) ^ α := by
    dsimp only [C]
    ring
  linarith

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 η hη_pos hη_le
  rcases lt_or_eq_of_le hη_le with hlt | rfl
  · exact theta_lower_of_eta_lt_half h1 h2 hη_pos hlt
  · exact Eventually.of_forall theta_lower_at_half

end OMA.R_Erdos30_erdos_30_R1_H1_R1_H1_R1_H2_R1
