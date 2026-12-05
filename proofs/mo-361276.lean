import OMAStatements.S_mo_361276
import Mathlib

open OMA.S_mo_361276

/-- The exponent sequence `S (k + 1) = (S k + 1) / b`. -/
noncomputable def OMA.S361276 (b : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (OMA.S361276 b k + 1) / b

theorem OMA.Snonneg361276 (b : ℝ) (hb : 0 < b) : ∀ k, 0 ≤ OMA.S361276 b k := by
  intro k
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    show 0 ≤ (OMA.S361276 b k + 1) / b
    positivity

theorem OMA.iter361276 (a b : ℝ) (ha : 0 < a) (_hb : 0 < b) (x : ℝ) (hx : 0 < x) : ∀ k : ℕ,
    (fun y : ℝ => (y / a) ^ (1 / b))^[k] x
      = a ^ (-(OMA.S361276 b k)) * x ^ ((1 / b) ^ k) := by
  intro k
  induction k with
  | zero =>
    show x = a ^ (-(0 : ℝ)) * x ^ ((1 / b) ^ 0)
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    show (a ^ (-(OMA.S361276 b k)) * x ^ ((1 / b) ^ k) / a) ^ (1 / b)
      = a ^ (-((OMA.S361276 b k + 1) / b)) * x ^ ((1 / b) ^ (k + 1))
    have h1 : a ^ (-(OMA.S361276 b k)) * x ^ ((1 / b) ^ k) / a
        = a ^ (-(OMA.S361276 b k + 1)) * x ^ ((1 / b) ^ k) := by
      rw [neg_add, Real.rpow_add ha, Real.rpow_neg_one]
      ring
    have e1 : -(OMA.S361276 b k + 1) * (1 / b) = -((OMA.S361276 b k + 1) / b) := by ring
    have e2 : (1 / b) ^ k * (1 / b) = (1 / b) ^ (k + 1) := (pow_succ _ _).symm
    rw [h1, Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul ha.le, ← Real.rpow_mul hx.le, e1, e2]

theorem OMA.root361276 (n : ℕ) : ∃ b ∈ Set.Icc (1 : ℝ) 2, b ^ (n + 1) - b ^ n - 1 = 0 := by
  have hcont : ContinuousOn (fun b : ℝ => b ^ (n + 1) - b ^ n - 1) (Set.Icc 1 2) :=
    Continuous.continuousOn (by fun_prop)
  have h := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun b : ℝ => b ^ (n + 1) - b ^ n - 1) 1)
      ((fun b : ℝ => b ^ (n + 1) - b ^ n - 1) 2) := by
    constructor
    · show (1 : ℝ) ^ (n + 1) - 1 ^ n - 1 ≤ 0
      simp
    · show (0 : ℝ) ≤ 2 ^ (n + 1) - 2 ^ n - 1
      have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      linarith
  obtain ⟨b, hb, hfb⟩ := h hmem
  exact ⟨b, hb, hfb⟩

theorem OMA.solution : type_of% @OMA.S_mo_361276.main := by
  intro n hn
  obtain ⟨b, hb12, hbroot⟩ := OMA.root361276 n
  have hb0 : 0 < b := by linarith [hb12.1]
  obtain ⟨a, ha0, hab⟩ : ∃ a : ℝ, 0 < a ∧ a * b = a ^ (-(OMA.S361276 b n)) := by
    have hSnn := OMA.Snonneg361276 b hb0 n
    generalize OMA.S361276 b n = S at hSnn ⊢
    refine ⟨b ^ (-(1 / (1 + S))), Real.rpow_pos_of_pos hb0 _, ?_⟩
    have h1S : (1 + S) ≠ 0 := by positivity
    have hu : 1 / (1 + S) * (1 + S) = 1 := one_div_mul_cancel h1S
    have hexp : -(1 / (1 + S)) + 1 = -(1 / (1 + S)) * -S := by linear_combination -hu
    calc b ^ (-(1 / (1 + S))) * b = b ^ (-(1 / (1 + S))) * b ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = b ^ (-(1 / (1 + S)) + 1) := (Real.rpow_add hb0 _ _).symm
      _ = b ^ (-(1 / (1 + S)) * -S) := by rw [hexp]
      _ = (b ^ (-(1 / (1 + S)))) ^ (-S) := Real.rpow_mul hb0.le _ _
  refine ⟨a, b, ha0, hb0, hbroot, ?_, ?_, ?_⟩
  · intro x hx
    have h1 : a * x ^ b / a = x ^ b := by field_simp
    rw [h1, ← Real.rpow_mul hx.le, mul_one_div_cancel hb0.ne', Real.rpow_one]
  · intro y hy
    have h1 : a * (y / a) = y := by field_simp
    rw [← Real.rpow_mul (div_pos hy ha0).le, one_div_mul_cancel hb0.ne', Real.rpow_one, h1]
  · intro x hx
    have hd := (Real.hasDerivAt_rpow_const (x := x) (p := b) (Or.inl hx.ne')).const_mul a
    have h1 : b ^ n * (b - 1) = 1 := by linear_combination hbroot
    have hexp : (1 / b) ^ n = b - 1 := by
      rw [one_div, inv_pow]
      exact (eq_inv_of_mul_eq_one_right h1).symm
    rw [OMA.iter361276 a b ha0 hb0 x hx n, ← hab, hexp, mul_assoc]
    exact hd
