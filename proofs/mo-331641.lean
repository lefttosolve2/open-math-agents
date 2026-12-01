import OMAStatements.S_mo_331641
import Mathlib

open intervalIntegral MeasureTheory.MeasureSpace Set Real Filter
-- no scoped Nat

namespace OMAPiSquare

noncomputable section

-- The integral identities and bounds are adapted from Bhavik Mehta's
-- Cartwright proof in Mathlib.Analysis.Real.Pi.Irrational.


private def I (n : ℕ) (θ : ℝ) : ℝ := ∫ x in (-1)..1, (1 - x ^ 2) ^ n * cos (x * θ)

variable {n : ℕ} {θ : ℝ}

private lemma I_zero : I 0 θ * θ = 2 * sin θ := by
  rw [mul_comm, I]
  simp [mul_integral_comp_mul_right, two_mul]

private lemma recursion' (n : ℕ) :
    I (n + 1) θ * θ ^ 2 = - (2 * 2 * ((n + 1) * (0 ^ n * cos θ))) +
      2 * (n + 1) * (2 * n + 1) * I n θ - 4 * (n + 1) * n * I (n - 1) θ := by
  rw [I]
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

private lemma recursion (n : ℕ) :
    I (n + 2) θ * θ ^ 2 =
      2 * (n + 2) * (2 * n + 3) * I (n + 1) θ - 4 * (n + 2) * (n + 1) * I n θ := by
  rw [recursion' (n + 1)]
  push_cast
  ring

private lemma I_one : I 1 θ * θ ^ 3 = 4 * sin θ - 4 * θ * cos θ := by
  rw [_root_.pow_succ, ← mul_assoc, recursion' 0, sub_mul, add_mul, mul_assoc _ (I 0 θ), I_zero]
  ring

private lemma I_pos : 0 < I n (π / 2) := by
  refine integral_pos (by simp) (by fun_prop) ?_ ⟨0, by simp⟩
  refine fun x hx => mul_nonneg (pow_nonneg ?_ _) ?_
  · rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le]
    exact ⟨hx.1.le, hx.2⟩
  refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;>
  nlinarith [hx.1, hx.2, pi_pos]

private lemma I_le (n : ℕ) : I n (π / 2) ≤ 2 := by
  rw [← norm_of_nonneg I_pos.le]
  refine (norm_integral_le_of_norm_le_const ?_).trans (show (1 : ℝ) * _ ≤ _ by norm_num)
  intro x hx
  simp only [uIoc_of_le, neg_le_self_iff, zero_le_one, mem_Ioc] at hx
  rw [norm_eq_abs, abs_mul, abs_pow]
  refine mul_le_one₀ (pow_le_one₀ (abs_nonneg _) ?_) (abs_nonneg _) (abs_cos_le_one _)
  rw [abs_le]
  constructor <;> nlinarith

-- If θ² = a/b, the normalized integrals satisfy an integer recurrence.
private theorem irrational_half_pi_sq : Irrational ((π / 2) ^ 2) := by
  rintro ⟨q, hq⟩
  let θ : ℝ := π / 2
  let a : ℤ := q.num
  let b : ℤ := q.den
  have hθpos : 0 < θ := pi_div_two_pos
  have hb : (0 : ℝ) < b := by
    dsimp [b]
    exact_mod_cast q.pos
  have hdiv : (a : ℝ) / (b : ℝ) = θ ^ 2 := by
    change (q.num : ℝ) / (q.den : ℝ) = (π / 2) ^ 2
    rw [← hq]
    exact_mod_cast Rat.num_div_den q
  have hθ : (a : ℝ) = θ ^ 2 * (b : ℝ) := (div_eq_iff hb.ne').mp hdiv
  have ha : (0 : ℝ) < a := by rw [hθ]; positivity
  let K (n : ℕ) : ℝ := I n θ * θ / (Nat.factorial n)
  let J (n : ℕ) : ℝ := K n * (a : ℝ) ^ n
  have hfac (n : ℕ) : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  have hK (n : ℕ) : K (n + 2) * θ ^ 2 =
      2 * (2 * (n : ℝ) + 3) * K (n + 1) - 4 * K n := by
    calc
      K (n + 2) * θ ^ 2 = (I (n + 2) θ * θ ^ 2) * (θ / (n + 2).factorial) := by
        dsimp [K]
        ring
      _ = _ := by
        rw [recursion]
        dsimp [K]
        rw [hfac (n + 1), hfac n]
        push_cast
        have hn : (n.factorial : ℝ) ≠ 0 := by positivity
        have hn₁ : (n : ℝ) + 1 ≠ 0 := by positivity
        have hn₂ : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
        field_simp
        ring
  have hJ (n : ℕ) : J (n + 2) =
      (2 * (b : ℝ) * (2 * (n : ℝ) + 3)) * J (n + 1) - (4 * (a : ℝ) * b) * J n := by
    calc
      J (n + 2) = (K (n + 2) * θ ^ 2) * ((b : ℝ) * (a : ℝ) ^ (n + 1)) := by
        dsimp [J]
        rw [pow_succ _ (n + 1)]
        linear_combination K (n + 2) * (a : ℝ) ^ (n + 1) * hθ
      _ = _ := by
        rw [hK]
        dsimp [J]
        rw [pow_succ _ n]
        ring
  have hJ₀ : J 0 = 2 := by
    have h := I_zero (θ := θ)
    rw [show sin θ = 1 from sin_pi_div_two] at h
    simpa [J, K] using h
  have hJ₁ : J 1 = (4 : ℝ) * b := by
    have h := I_one (θ := θ)
    rw [show sin θ = 1 from sin_pi_div_two, show cos θ = 0 from cos_pi_div_two] at h
    norm_num at h
    calc
      J 1 = I 1 θ * θ * (a : ℝ) := by simp [J, K]
      _ = (I 1 θ * θ ^ 3) * (b : ℝ) := by rw [hθ]; ring
      _ = _ := by rw [h]
  have hJint (n : ℕ) : ∃ z : ℤ, J n = z := by
    induction n using Nat.twoStepInduction with
    | zero => exact ⟨2, by simpa using hJ₀⟩
    | one => exact ⟨4 * b, by push_cast; exact hJ₁⟩
    | more n ih₀ ih₁ =>
      obtain ⟨u, hu⟩ := ih₀
      obtain ⟨v, hv⟩ := ih₁
      refine ⟨2 * b * (2 * (n : ℤ) + 3) * v - 4 * a * b * u, ?_⟩
      rw [hJ, hu, hv]
      push_cast
      rfl
  have hJ_eq (n : ℕ) : J n = I n θ * (θ * ((a : ℝ) ^ n / (Nat.factorial n))) := by
    dsimp [J, K]
    ring
  have hlim : Tendsto (fun n : ℕ => θ * ((a : ℝ) ^ n / (Nat.factorial n))) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop (a : ℝ)).const_mul θ
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).exists
  have ht : 0 < θ * ((a : ℝ) ^ n / (Nat.factorial n)) := by positivity
  have hpos : 0 < J n := by
    rw [hJ_eq]
    exact mul_pos I_pos ht
  have hlt : J n < 1 := by
    rw [hJ_eq]
    exact (mul_le_mul_of_nonneg_right (I_le n) ht.le).trans_lt (by linarith)
  obtain ⟨z, hz⟩ := hJint n
  rw [hz] at hpos hlt
  norm_cast at hpos hlt
  omega

end

end OMAPiSquare

theorem OMA.solution : type_of% @OMA.S_mo_331641.main := by
  have hpi2 : Irrational (Real.pi ^ 2) := by
    apply Irrational.of_div_natCast 4
    rw [show Real.pi ^ 2 / (↑(4 : ℕ) : ℝ) = (Real.pi / 2) ^ 2 by push_cast; ring]
    exact OMAPiSquare.irrational_half_pi_sq
  refine ⟨irrational_pi, hpi2, ?_⟩
  rw [hasSum_zeta_two.tsum_eq]
  simpa only [Nat.cast_ofNat] using hpi2.div_natCast (show (6 : ℕ) ≠ 0 by decide)

