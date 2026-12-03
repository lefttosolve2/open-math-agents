import OMAStatements.S_mo_415025
import Mathlib

open Filter Topology

theorem OMA.dvd415025 (p : ℕ) (hp : 0 < p) : ∀ k : ℕ, p ^ k ∣ (k * p).factorial := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (k * p).factorial ∣ (k * p + p - 1).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have h2 : ((k + 1) * p).factorial = (k * p + p) * (k * p + p - 1).factorial := by
      rw [Nat.succ_mul]
      exact (Nat.mul_factorial_pred (by omega)).symm
    have h3 : p ∣ k * p + p := ⟨k + 1, by ring⟩
    rw [h2, pow_succ, mul_comm (p ^ k) p]
    exact Nat.mul_dvd_mul h3 (ih.trans h1)

theorem OMA.norm415025 (p : ℕ) [hp : Fact p.Prime] (N : ℕ) :
    ‖((N.factorial : ℕ) : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ (N / p) := by
  have hdvd : p ^ (N / p) ∣ N.factorial :=
    (OMA.dvd415025 p hp.out.pos (N / p)).trans
      (Nat.factorial_dvd_factorial (Nat.div_mul_le_self N p))
  obtain ⟨m, hm⟩ := hdvd
  rw [hm]
  push_cast
  rw [norm_mul, norm_pow, Padic.norm_p]
  have h1 : ‖((m : ℕ) : ℚ_[p])‖ ≤ 1 := by
    have h2 := Padic.norm_int_le_one (p := p) (m : ℤ)
    simpa using h2
  have h0 : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ (N / p) := by positivity
  calc ((p : ℝ)⁻¹) ^ (N / p) * ‖((m : ℕ) : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ (N / p) * 1 :=
        mul_le_mul_of_nonneg_left h1 h0
    _ = ((p : ℝ)⁻¹) ^ (N / p) := mul_one _

theorem OMA.bound415025 (p : ℕ) [hp : Fact p.Prime] :
    Tendsto (fun N : ℕ => ((p : ℝ)⁻¹) ^ (N / p)) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hdiv : Tendsto (fun N : ℕ => N / p) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b * p, fun N hN => (Nat.le_div_iff_mul_le hp.out.pos).2 hN⟩
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)).comp hdiv

theorem OMA.solution : type_of% @OMA.S_mo_415025.main := by
  intro p hp
  have hfact : Tendsto (fun N : ℕ => ((N.factorial : ℕ) : ℚ_[p])) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N => OMA.norm415025 p N) (OMA.bound415025 p)
  constructor
  · have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p])
        = ((N.factorial : ℕ) : ℚ_[p]) - 1 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast [Nat.factorial_succ]
        ring
    simp only [hsum]
    have h1 := hfact.sub_const 1
    simpa using h1
  · have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p])
        = ((N.factorial : ℕ) : ℚ_[p]) * ((N : ℚ_[p]) - 1) + 1 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast [Nat.factorial_succ]
        ring
    simp only [hsum]
    have hprod : Tendsto (fun N : ℕ => ((N.factorial : ℕ) : ℚ_[p]) * ((N : ℚ_[p]) - 1)) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm (fun N => ?_) (OMA.bound415025 p)
      rw [norm_mul]
      have h1 : ‖((N : ℚ_[p]) - 1)‖ ≤ 1 := by
        have h2 := Padic.norm_int_le_one (p := p) ((N : ℤ) - 1)
        simpa using h2
      calc ‖((N.factorial : ℕ) : ℚ_[p])‖ * ‖((N : ℚ_[p]) - 1)‖
          ≤ ((p : ℝ)⁻¹) ^ (N / p) * 1 :=
            mul_le_mul (OMA.norm415025 p N) h1 (norm_nonneg _) (by positivity)
        _ = ((p : ℝ)⁻¹) ^ (N / p) := mul_one _
    have h1 := hprod.add_const 1
    simpa using h1
