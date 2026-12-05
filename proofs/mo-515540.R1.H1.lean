import OMAReductions.R_mo_515540_R1
import Mathlib

-- Step mo-515540.R1.H1: hypothesis H1 of reduction mo-515540.R1
-- Credit: @ryanchard

open Finset

/-- Dirichlet kernel times `sin θ`. -/
lemma OMA_fej_dir (θ : ℝ) (j : ℕ) :
    (1 + 2 * ∑ k ∈ range j, Real.cos (2 * ((k : ℝ) + 1) * θ)) * Real.sin θ
      = Real.sin ((2 * j + 1) * θ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, show ∀ S c s : ℝ, (1 + 2 * (S + c)) * s = (1 + 2 * S) * s + 2 * c * s
      from fun _ _ _ => by ring, ih]
    have h1 : (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ = (2 * (j : ℝ) + 2) * θ + θ := by push_cast; ring
    have h2 : (2 * (j : ℝ) + 1) * θ = (2 * (j : ℝ) + 2) * θ - θ := by ring
    have h3 : 2 * ((j : ℝ) + 1) * θ = (2 * (j : ℝ) + 2) * θ := by ring
    rw [h1, h2, h3, Real.sin_add, Real.sin_sub]
    ring

/-- Telescoping of `sin((2j+1)θ) sin θ`. -/
lemma OMA_fej_sq (θ : ℝ) (N : ℕ) :
    ∑ j ∈ range N, Real.sin ((2 * j + 1) * θ) * Real.sin θ = Real.sin (N * θ) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    have h1 : ((N + 1 : ℕ) : ℝ) * θ = N * θ + θ := by push_cast; ring
    have h2 : (2 * (N : ℝ) + 1) * θ = 2 * (N * θ) + θ := by ring
    rw [h1, h2, Real.sin_add, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (-(Real.sin (N * θ)) ^ 2) * (Real.sin_sq_add_cos_sq θ)
      + (Real.sin θ) ^ 2 * Real.sin_sq_add_cos_sq (N * θ)

/-- Fejér weights as a sum of Dirichlet kernels. -/
lemma OMA_fej_comb (c : ℕ → ℝ) (N : ℕ) :
    (N : ℝ) + 2 * ∑ k ∈ range N, ((N : ℝ) - (k + 1)) * c (k + 1)
      = ∑ j ∈ range N, (1 + 2 * ∑ k ∈ range j, c (k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ (fun j => (1 + 2 * ∑ k ∈ range j, c (k + 1))), ← ih]
    have : ∑ k ∈ range N, (((N + 1 : ℕ) : ℝ) - (k + 1)) * c (k + 1)
        = ∑ k ∈ range N, ((N : ℝ) - (k + 1)) * c (k + 1) + ∑ k ∈ range N, c (k + 1) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun k _ => ?_; push_cast; ring
    rw [this]; push_cast; ring

lemma OMA_fej_identity (M : ℕ) (y : ℝ) :
    ((M : ℝ) + 1) * (1 + 2 * ∑ h ∈ Icc (1 : ℕ) M,
      (1 - (h : ℝ) / ((M + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * y))
      * Real.sin (Real.pi * y) ^ 2 = Real.sin (((M + 1 : ℕ) : ℝ) * (Real.pi * y)) ^ 2 := by
  set θ := Real.pi * y
  have hM : ((M : ℝ) + 1) ≠ 0 := by positivity
  have hsum : ∑ h ∈ Icc (1 : ℕ) M,
      (1 - (h : ℝ) / ((M + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * y)
      = (∑ k ∈ range (M + 1), (((M + 1 : ℕ) : ℝ) - (k + 1)) * Real.cos (2 * ((k : ℝ) + 1) * θ))
        / ((M : ℝ) + 1) := by
    rw [show Icc (1 : ℕ) M = Ico 1 (M + 1) by ext; simp only [mem_Icc, mem_Ico]; omega,
      sum_Ico_eq_sum_range, Nat.add_sub_cancel, sum_range_succ]
    push_cast
    rw [show ((M : ℝ) + 1 - (M + 1)) = 0 by ring, zero_mul, add_zero, sum_div]
    refine sum_congr rfl fun k _ => ?_
    have : 2 * Real.pi * ((1 : ℝ) + k) * y = 2 * ((k : ℝ) + 1) * θ := by simp only [θ]; ring
    rw [this]
    field_simp
    ring
  rw [hsum, ← OMA_fej_sq]
  have hcomb := OMA_fej_comb (fun h => Real.cos (2 * (h : ℝ) * θ)) (M + 1)
  push_cast at hcomb
  have : ((M : ℝ) + 1) * (1 + 2 * ((∑ k ∈ range (M + 1),
      ((M : ℝ) + 1 - (k + 1)) * Real.cos (2 * ((k : ℝ) + 1) * θ)) / ((M : ℝ) + 1)))
      = ∑ j ∈ range (M + 1), (1 + 2 * ∑ k ∈ range j, Real.cos (2 * ((k : ℝ) + 1) * θ)) := by
    set S := ∑ k ∈ range (M + 1), ((M : ℝ) + 1 - (k + 1)) * Real.cos (2 * ((k : ℝ) + 1) * θ)
    have key : ((M : ℝ) + 1) * (2 * (S / ((M : ℝ) + 1))) = 2 * S := by field_simp
    rw [← hcomb, mul_add, mul_one, key]
  push_cast
  rw [this, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [sq, ← mul_assoc, OMA_fej_dir]

theorem OMA.solution : OMA.R_mo_515540_R1.H1 := by
  intro q hq x hx
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  set y := x + 1 / (2 * (q : ℝ)) with hy
  set F := 1 + 2 * ∑ h ∈ Finset.Icc (1 : ℕ) (2 * q ^ 2),
      (1 - (h : ℝ) / ((2 * q ^ 2 + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * y) with hF
  have hid := OMA_fej_identity (2 * q ^ 2) y
  rw [← hF] at hid
  -- lower bound for sin (π y) ^ 2
  have ht : Int.fract y = Int.fract x + 1 / (2 * (q : ℝ)) := by
    rw [Int.fract_eq_iff]
    refine ⟨by have := Int.fract_nonneg x; positivity, ?_, ⌊x⌋, ?_⟩
    · have : 1 / (2 * (q : ℝ)) < 1 / (q : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hqpos]; linarith
      linarith
    · rw [hy, Int.fract]; ring
  set t := Int.fract y
  have ht1 : 1 / (2 * (q : ℝ)) ≤ t := by rw [ht]; linarith [Int.fract_nonneg x]
  have ht2 : t ≤ 1 - 1 / (2 * (q : ℝ)) := by
    rw [ht]
    have : 1 / (q : ℝ) = 2 * (1 / (2 * (q : ℝ))) := by field_simp
    linarith
  have hsin_t : 1 / (q : ℝ) ≤ Real.sin (Real.pi * t) := by
    have key : ∀ u : ℝ, 1 / (2 * (q : ℝ)) ≤ u → u ≤ 1 / 2 → 1 / (q : ℝ) ≤ Real.sin (Real.pi * u) := by
      intro u hu1 hu2
      have hu0 : 0 ≤ u := le_trans (by positivity) hu1
      have := Real.mul_le_sin (x := Real.pi * u) (by positivity) (by nlinarith [Real.pi_pos])
      have e : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp
      rw [e] at this
      have : 1 / (q : ℝ) = 2 * (1 / (2 * (q : ℝ))) := by field_simp
      linarith
    rcases le_total t (1 / 2) with h | h
    · exact key t ht1 h
    · have := key (1 - t) (by linarith) (by linarith)
      rwa [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub] at this
  have hsy : Real.sin (Real.pi * y) ^ 2 = Real.sin (Real.pi * t) ^ 2 := by
    have : Real.pi * y = Real.pi * t + (⌊y⌋ : ℝ) * Real.pi := by
      conv_lhs => rw [← Int.floor_add_fract y]
      ring
    rw [this, Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul,
      show ((⌊y⌋ : ℤ) * ((2 : ℕ) : ℤ)) = 2 * ⌊y⌋ by push_cast; ring, zpow_mul]
    norm_num
  have hlow : 1 / (q : ℝ) ^ 2 ≤ Real.sin (Real.pi * y) ^ 2 := by
    rw [hsy, one_div, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by rw [← one_div]; exact hsin_t) 2
  have hup : Real.sin (((2 * q ^ 2 + 1 : ℕ) : ℝ) * (Real.pi * y)) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]; exact Real.abs_sin_le_one _
  by_contra hcon
  push Not at hcon
  have hM : ((2 * q ^ 2 : ℕ) : ℝ) + 1 = 2 * (q : ℝ) ^ 2 + 1 := by push_cast; ring
  rw [hM] at hid
  have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  have hprod : 1 < (2 * (q : ℝ) ^ 2 + 1) * F * Real.sin (Real.pi * y) ^ 2 := by
    have h1 : (2 * (q : ℝ) ^ 2 + 1) * (1 / 2) * (1 / (q : ℝ) ^ 2)
        ≤ (2 * (q : ℝ) ^ 2 + 1) * F * Real.sin (Real.pi * y) ^ 2 := by
      have hA : 0 ≤ 2 * (q : ℝ) ^ 2 + 1 := by positivity
      apply mul_le_mul (mul_le_mul_of_nonneg_left hcon hA) hlow (by positivity)
      exact mul_nonneg hA (by linarith)
    have h2 : 1 < (2 * (q : ℝ) ^ 2 + 1) * (1 / 2) * (1 / (q : ℝ) ^ 2) := by
      rw [show (2 * (q : ℝ) ^ 2 + 1) * (1 / 2) * (1 / (q : ℝ) ^ 2) = 1 + 1 / (2 * (q : ℝ) ^ 2) by
        field_simp]
      have : 0 < 1 / (2 * (q : ℝ) ^ 2) := by positivity
      linarith
    linarith
  linarith
