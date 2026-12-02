import OMAStatements.S_mo_331641
import Mathlib

namespace W26Pi

open intervalIntegral MeasureTheory.MeasureSpace Set Real
open scoped Nat

noncomputable def W26I (n : ℕ) (θ : ℝ) : ℝ := ∫ x in (-1)..1, (1 - x ^ 2) ^ n * cos (x * θ)

variable {n : ℕ} {θ : ℝ}

lemma W26I_zero : W26I 0 θ * θ = 2 * sin θ := by
  rw [mul_comm, W26I]
  simp [mul_integral_comp_mul_right, two_mul]

lemma W26rec' (n : ℕ) :
    W26I (n + 1) θ * θ ^ 2 = - (2 * 2 * ((n + 1) * (0 ^ n * cos θ))) +
      2 * (n + 1) * (2 * n + 1) * W26I n θ - 4 * (n + 1) * n * W26I (n - 1) θ := by
  rw [W26I]
  let f (x : ℝ) : ℝ := 1 - x ^ 2
  let u₁ (x : ℝ) : ℝ := f x ^ (n + 1)
  let u₁' (x : ℝ) : ℝ := - (2 * (n + 1) * x * f x ^ n)
  let v₁ (x : ℝ) : ℝ := sin (x * θ)
  let v₁' (x : ℝ) : ℝ := cos (x * θ) * θ
  let u₂ (x : ℝ) : ℝ := x * (f x) ^ n
  let u₂' (x : ℝ) : ℝ := (f x) ^ n - 2 * n * x ^ 2 * (f x) ^ (n - 1)
  let v₂ (x : ℝ) : ℝ := cos (x * θ)
  let v₂' (x : ℝ) : ℝ := -sin (x * θ) * θ
  have hfd : Continuous f := by fun_prop
  have hu₁d : Continuous u₁' := by fun_prop
  have hv₁d : Continuous v₁' := by fun_prop
  have hu₂d : Continuous u₂' := by fun_prop
  have hv₂d : Continuous v₂' := by fun_prop
  have hu₁_eval_one : u₁ 1 = 0 := by simp only [u₁, f]; simp
  have hu₁_eval_neg_one : u₁ (-1) = 0 := by simp only [u₁, f]; simp
  have t : u₂ 1 * v₂ 1 - u₂ (-1) * v₂ (-1) = 2 * (0 ^ n * cos θ) := by simp [u₂, v₂, f, ← two_mul]
  have hf (x) : HasDerivAt f (- 2 * x) x := by
    convert! (hasDerivAt_pow 2 x).const_sub 1 using 1
    simp
  have hu₁ (x) : HasDerivAt u₁ (u₁' x) x := by
    convert! (hf x).pow _ using 1
    simp only [Nat.add_succ_sub_one, u₁', Nat.cast_add_one]
    ring
  have hv₁ (x) : HasDerivAt v₁ (v₁' x) x := (hasDerivAt_mul_const θ).sin
  have hu₂ (x) : HasDerivAt u₂ (u₂' x) x := by
    convert! (hasDerivAt_id' x).fun_mul ((hf x).fun_pow _) using 1
    simp only [u₂']
    ring
  have hv₂ (x) : HasDerivAt v₂ (v₂' x) x := (hasDerivAt_mul_const θ).cos
  convert_to (∫ (x : ℝ) in (-1)..1, u₁ x * v₁' x) * θ = _ using 1
  · simp_rw [u₁, v₁', f, ← intervalIntegral.integral_mul_const, sq θ, mul_assoc]
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₁ x) (fun x _ => hv₁ x)
    (hu₁d.intervalIntegrable _ _) (hv₁d.intervalIntegrable _ _), hu₁_eval_one, hu₁_eval_neg_one,
    zero_mul, zero_mul, sub_zero, zero_sub, ← integral_neg, ← integral_mul_const]
  convert_to ((-2 : ℝ) * (n + 1)) * ∫ (x : ℝ) in (-1)..1, (u₂ x * v₂' x) = _ using 1
  · rw [← integral_const_mul]
    congr 1 with x
    dsimp [u₁', v₁, u₂, v₂']
    ring
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₂ x) (fun x _ => hv₂ x)
    (hu₂d.intervalIntegrable _ _) (hv₂d.intervalIntegrable _ _),
    mul_sub, t, neg_mul, neg_mul, neg_mul, sub_neg_eq_add]
  have (x : _) : u₂' x = (2 * n + 1) * f x ^ n - 2 * n * f x ^ (n - 1) := by
    cases n with
    | zero => simp [u₂']
    | succ n => ring!
  simp_rw [this, sub_mul, mul_assoc _ _ (v₂ _)]
  have : Continuous v₂ := by fun_prop
  rw [mul_mul_mul_comm, integral_sub, mul_sub, add_sub_assoc]
  · congr 1
    simp_rw [integral_const_mul]
    ring!
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma W26rec (n : ℕ) :
    W26I (n + 2) θ * θ ^ 2 =
      2 * (n + 2) * (2 * n + 3) * W26I (n + 1) θ - 4 * (n + 2) * (n + 1) * W26I n θ := by
  rw [W26rec' (n + 1)]
  push_cast
  ring


lemma W26I_one : W26I 1 θ * θ ^ 3 = 4 * sin θ - 4 * θ * cos θ := by
  rw [_root_.pow_succ, ← mul_assoc, W26rec' 0, sub_mul, add_mul, mul_assoc _ (W26I 0 θ), W26I_zero]
  ring

lemma W26I_pos : 0 < W26I n (π / 2) := by
  refine integral_pos (by simp) (by fun_prop) ?_ ⟨0, by simp⟩
  refine fun x hx => mul_nonneg (pow_nonneg ?_ _) ?_
  · rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le]
    exact ⟨hx.1.le, hx.2⟩
  refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;>
  nlinarith [hx.1, hx.2, pi_pos]

lemma W26I_le (n : ℕ) : W26I n (π / 2) ≤ 2 := by
  rw [← norm_of_nonneg W26I_pos.le]
  refine (norm_integral_le_of_norm_le_const ?_).trans (show (1 : ℝ) * _ ≤ _ by norm_num)
  intro x hx
  simp only [uIoc_of_le, neg_le_self_iff, zero_le_one, mem_Ioc] at hx
  rw [norm_eq_abs, abs_mul, abs_pow]
  refine mul_le_one₀ (pow_le_one₀ (abs_nonneg _) ?_) (abs_nonneg _) (abs_cos_le_one _)
  rw [abs_le]
  constructor <;> nlinarith

noncomputable def sq (n : ℕ) : ℝ := W26I n (π / 2) * (π / 2) ^ (2 * n + 1) / n !

lemma sq_rec (n : ℕ) : sq (n + 2) = 2 * (2 * n + 3) * sq (n + 1) - 4 * (π / 2) ^ 2 * sq n := by
  have h := W26rec (θ := π / 2) n
  simp only [sq]
  have e1 : ((n + 2 : ℕ) ! : ℝ) = (n + 2) * (n + 1) * n ! := by
    push_cast [Nat.factorial_succ]; ring
  have e2 : ((n + 1 : ℕ) ! : ℝ) = (n + 1) * n ! := by
    push_cast [Nat.factorial_succ]; ring
  have hf : (0 : ℝ) < n ! := by positivity
  rw [e1, e2]
  field_simp
  linear_combination 4 * (π / 2) ^ (2 * n + 3) * h

lemma sq_zero : sq 0 = 2 := by
  simp [sq, W26I_zero]

lemma sq_one : sq 1 = 4 := by
  simp [sq, W26I_one]

def Z (a b : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => 4 * b
  | n + 2 => 2 * (2 * n + 3) * b * Z a b (n + 1) - 4 * a * b * Z a b n

lemma Z_eq (a : ℤ) (b : ℕ) (hb : 0 < b) (h : (π / 2) ^ 2 = a / b) :
    ∀ n, (Z a b n : ℝ) = (b : ℝ) ^ n * sq n
  | 0 => by simp [Z, sq_zero]
  | 1 => by simp [Z, sq_one]; ring
  | n + 2 => by
    have h1 := Z_eq a b hb h (n + 1)
    have h0 := Z_eq a b hb h n
    have hb' : (b : ℝ) ≠ 0 := by positivity
    simp only [Z]
    push_cast
    rw [h1, h0, sq_rec, h]
    field_simp
    ring

lemma irr_pi_sq : Irrational (π ^ 2) := by
  have key : Irrational ((π / 2) ^ 2) := by
    intro ⟨q, hq⟩
    obtain ⟨a, b, hb, h⟩ : ∃ (a : ℤ) (b : ℕ), 0 < b ∧ (π / 2) ^ 2 = a / b :=
      ⟨q.num, q.den, q.pos, by rw [← hq]; exact_mod_cast (Rat.num_div_den _).symm⟩
    have ha : (0 : ℝ) < a := by
      have : 0 < (a : ℝ) / b := h ▸ (by positivity)
      rwa [lt_div_iff₀ (by positivity), zero_mul] at this
    have hpi2 : π / 2 < 2 := by linarith [pi_lt_four]
    have bound : ∀ n, (Z a b n : ℝ) = (a : ℝ) ^ n / n ! * (W26I n (π / 2) * (π / 2)) := by
      intro n
      rw [Z_eq a b hb h n, sq, pow_succ, pow_mul, h]
      have hb' : (b : ℝ) ≠ 0 := by positivity
      rw [div_pow]
      field_simp
    have tend := FloorSemiring.tendsto_pow_div_factorial_atTop (a : ℝ)
    have ev := tend.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)
    obtain ⟨n, hn⟩ := ev.exists
    have hpos : 0 < (Z a b n : ℝ) := by
      rw [bound]; have := W26I_pos (n := n); positivity
    have hlt : (Z a b n : ℝ) < 1 := by
      rw [bound]
      have h1 := W26I_le n
      have h2 := W26I_pos (n := n)
      have h3 : W26I n (π / 2) * (π / 2) ≤ 4 := by nlinarith [pi_pos]
      have h4 : 0 ≤ (a : ℝ) ^ n / n ! := by positivity
      nlinarith
    have : (0 : ℤ) < Z a b n ∧ Z a b n < 1 := ⟨by exact_mod_cast hpos, by exact_mod_cast hlt⟩
    omega
  have : (π / 2) ^ 2 = π ^ 2 / ((4 : ℕ) : ℝ) := by push_cast; ring
  rw [this] at key
  exact key.of_div_natCast 4

end W26Pi

theorem OMA.solution : type_of% @OMA.S_mo_331641.main := by
  have h2 := W26Pi.irr_pi_sq
  refine ⟨h2.of_pow 2, h2, ?_⟩
  rw [hasSum_zeta_two.tsum_eq]
  have : Real.pi ^ 2 / 6 = Real.pi ^ 2 / ((6 : ℕ) : ℝ) := by norm_num
  rw [this]
  exact h2.div_natCast (by norm_num)
