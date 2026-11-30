import OMAStatements.S_mo_277662
import Mathlib

open OMA.S_mo_277662 in
theorem OMA.solution : type_of% @OMA.S_mo_277662.main := by
  intro p hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  set q := 1 - p with hq
  set L := Real.log q with hL
  set lp := Real.log p with hlp
  have hr0 : 0 ≤ q ^ 2 := by positivity
  have hr1 : q ^ 2 < 1 := by nlinarith
  have hf0 : HasSum (fun i : ℕ => (q ^ 2) ^ i) (1 - q ^ 2)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have hf1 : HasSum (fun i : ℕ => (i : ℝ) * (q ^ 2) ^ i) (q ^ 2 / (1 - q ^ 2) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
  have hg0 : HasSum (fun d : ℕ => q ^ d) (1 - q)⁻¹ := hasSum_geometric_of_lt_one hq0.le hq1
  have hg1 : HasSum (fun d : ℕ => (d : ℝ) * q ^ d) (q / (1 - q) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1)
  have nf0 : ∀ i : ℕ, 0 ≤ (q ^ 2) ^ i := fun i => by positivity
  have nf1 : ∀ i : ℕ, 0 ≤ (i : ℝ) * (q ^ 2) ^ i := fun i => by positivity
  have ng0 : ∀ d : ℕ, 0 ≤ q ^ d := fun d => by positivity
  have ng1 : ∀ d : ℕ, 0 ≤ (d : ℝ) * q ^ d := fun d => by positivity
  have h00 := hf0.mul hg0 (hf0.summable.mul_of_nonneg hg0.summable nf0 ng0)
  have h10 := hf1.mul hg0 (hf1.summable.mul_of_nonneg hg0.summable nf1 ng0)
  have h01 := hf0.mul hg1 (hf0.summable.mul_of_nonneg hg1.summable nf0 ng1)
  -- diagonal part
  have hD : HasSum (fun i : ℕ => Pdiag p i * Real.log (Pdiag p i))
      ((2 * p ^ 2 * lp) * (1 - q ^ 2)⁻¹ + (2 * p ^ 2 * L) * (q ^ 2 / (1 - q ^ 2) ^ 2)) := by
    have e : (fun i : ℕ => Pdiag p i * Real.log (Pdiag p i)) =
        fun i : ℕ => (2 * p ^ 2 * lp) * (q ^ 2) ^ i + (2 * p ^ 2 * L) * ((i : ℝ) * (q ^ 2) ^ i) := by
      funext i
      have hl : Real.log (Pdiag p i) = 2 * ((i : ℝ) * L + lp) := by
        simp only [Pdiag]
        rw [Real.log_pow, Real.log_mul (by positivity) hp0.ne', Real.log_pow]
        push_cast
        ring
      rw [hl]
      simp only [Pdiag]
      rw [← hq]
      have : ((q ^ i * p) ^ 2) = p ^ 2 * (q ^ 2) ^ i := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i 2]
        ring
      rw [this]
      ring
    rw [e]
    exact (hf0.mul_left _).add (hf1.mul_left _)
  -- off-diagonal part
  have hO : HasSum (fun x : ℕ × ℕ => Poff p x * Real.log (Poff p x))
      ((2 * p ^ 2 * q * (Real.log 2 + 2 * lp + L)) * ((1 - q ^ 2)⁻¹ * (1 - q)⁻¹) +
        (2 * p ^ 2 * q * (2 * L)) * (q ^ 2 / (1 - q ^ 2) ^ 2 * (1 - q)⁻¹) +
        (2 * p ^ 2 * q * L) * ((1 - q ^ 2)⁻¹ * (q / (1 - q) ^ 2))) := by
    have e : (fun x : ℕ × ℕ => Poff p x * Real.log (Poff p x)) =
        fun x : ℕ × ℕ => (2 * p ^ 2 * q * (Real.log 2 + 2 * lp + L)) * ((q ^ 2) ^ x.1 * q ^ x.2) +
          (2 * p ^ 2 * q * (2 * L)) * (((x.1 : ℝ) * (q ^ 2) ^ x.1) * q ^ x.2) +
          (2 * p ^ 2 * q * L) * ((q ^ 2) ^ x.1 * ((x.2 : ℝ) * q ^ x.2)) := by
      funext x
      obtain ⟨i, d⟩ := x
      have hP : Poff p (i, d) = 2 * p ^ 2 * q * ((q ^ 2) ^ i * q ^ d) := by
        simp only [Poff]
        rw [← hq]
        have e1 : (q ^ 2) ^ i = q ^ i * q ^ i := by rw [← pow_mul, mul_comm, pow_mul, sq]
        have e2 : q ^ (i + d + 1) = q ^ i * q ^ d * q := by rw [pow_succ, pow_add]
        rw [e1, e2]
        ring
      have hl : Real.log (Poff p (i, d)) =
          Real.log 2 + 2 * lp + L + 2 * (i : ℝ) * L + (d : ℝ) * L := by
        simp only [Poff]
        rw [← hq, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hp0.ne',
          Real.log_mul (by positivity) hp0.ne', Real.log_pow, Real.log_pow]
        push_cast
        ring
      rw [hl, hP]
      ring
    rw [e]
    exact ((h00.mul_left _).add (h10.mul_left _)).add (h01.mul_left _)
  simp only [entropy2]
  rw [hD.tsum_eq, hO.tsum_eq]
  have h1q : 1 - q = p := by rw [hq]; ring
  have h1q2 : 1 - q ^ 2 = p * (2 - p) := by rw [hq]; ring
  have h2p : 2 - p ≠ 0 := by intro h; linarith
  rw [h1q, h1q2]
  rw [hq]
  field_simp
  ring
