import OMAStatements.S_mo_415025
import Mathlib

open Filter Topology

/-- Telescoping: the partial sums of `n * n!` equal `N! - 1` in any commutative ring. -/
lemma OMA.tele1 {K : Type*} [CommRing K] (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : K) = (N.factorial : K) - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

/-- Telescoping: the partial sums of `n! * (n^2+1)` equal `N! * (N - 1) + 1`. -/
lemma OMA.tele2 {K : Type*} [CommRing K] (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n.factorial * (n ^ 2 + 1) : ℕ) : K)
      = (N.factorial : K) * ((N : K) - 1) + 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

/-- `p ^ k` divides `(p * k)!`. -/
lemma OMA.pow_dvd_fact (p : ℕ) (hp : 0 < p) (k : ℕ) : p ^ k ∣ (p * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : p ∣ p.factorial := Nat.dvd_factorial hp le_rfl
    have h2 : (p * k).factorial * p.factorial ∣ (p * k + p).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial_add _ _
    rw [pow_succ, Nat.mul_succ]
    exact (mul_dvd_mul ih h1).trans h2

/-- `N!` tends to `0` in `ℚ_[p]`. -/
lemma OMA.fact_tendsto (p : ℕ) [Fact p.Prime] :
    Tendsto (fun N : ℕ => (N.factorial : ℚ_[p])) atTop (𝓝 0) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlim : Tendsto (fun k : ℕ => ((p : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).2 ε hε).exists
  refine ⟨p * k, fun N hN => ?_⟩
  obtain ⟨m, hm⟩ := (OMA.pow_dvd_fact p hp.pos k).trans (Nat.factorial_dvd_factorial hN)
  have hm1 : ‖(m : ℚ_[p])‖ ≤ 1 := by
    simpa using Padic.norm_int_le_one (p := p) (m : ℤ)
  rw [Real.dist_eq, sub_zero, abs_norm, hm]
  push_cast
  rw [norm_mul, norm_pow, Padic.norm_p]
  calc ((p : ℝ)⁻¹) ^ k * ‖(m : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ k * 1 :=
        mul_le_mul_of_nonneg_left hm1 (by positivity)
    _ < ε := by rw [mul_one]; exact hk

theorem OMA.solution : type_of% @OMA.S_mo_415025.main := by
  intro p _
  have h0 := OMA.fact_tendsto p
  constructor
  · rw [show (fun N : ℕ => ∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p]))
        = fun N : ℕ => (N.factorial : ℚ_[p]) - 1 from funext fun N => OMA.tele1 N]
    simpa using h0.sub_const 1
  · rw [show (fun N : ℕ => ∑ n ∈ Finset.range N, ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p]))
        = fun N : ℕ => (N.factorial : ℚ_[p]) * ((N : ℚ_[p]) - 1) + 1
        from funext fun N => OMA.tele2 N]
    have h1 : Tendsto (fun N : ℕ => (N.factorial : ℚ_[p]) * ((N : ℚ_[p]) - 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun N => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 h0)
      have hN : ‖(N : ℚ_[p]) - 1‖ ≤ 1 := by
        simpa using Padic.norm_int_le_one (p := p) ((N : ℤ) - 1)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hN
    simpa using h1.add_const 1
