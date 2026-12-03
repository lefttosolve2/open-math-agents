import OMAStatements.S_mo_415025
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace OMA.P_mo_415025

open Filter Topology

/-- Telescoping sum: `∑_{n < N} n * n! = N! - 1` (in `ℤ` or `ℚ_[p]`). -/
private lemma sum_mul_factorial (p : ℕ) [Fact p.Prime] (N : ℕ) :
    (∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p])) =
      ((N.factorial : ℕ) : ℚ_[p]) - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

/-- Telescoping sum: for `N ≥ 1`, `∑_{n < N} n! * (n^2 + 1) = 1 + (N - 1) * N!` in `ℚ_[p]`. -/
private lemma sum_factorial_sq_add_one (p : ℕ) [Fact p.Prime] (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p])) =
      1 + ((N * (N + 1).factorial : ℕ) : ℚ_[p]) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ (N + 1)]
    push_cast
    ring

/-- The `p`-adic norm of `N!` tends to `0` as `N → ∞`. -/
private lemma tendsto_factorial_padic_zero (p : ℕ) [Fact p.Prime] :
    Tendsto (fun N : ℕ => ((N.factorial : ℕ) : ℚ_[p])) atTop (𝓝 0) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hgeom : Tendsto (fun k : ℕ => ((p : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  rw [Metric.tendsto_atTop] at hgeom
  obtain ⟨K, hK⟩ := hgeom ε hε
  refine ⟨p * K, fun N hN => ?_⟩
  rw [dist_zero_right]
  have hdiv : p ^ K ∣ N.factorial := by
    have h1 : p ^ K ∣ (p * K).factorial := by
      -- Product of p, 2p, ..., Kp divides (p*K)!; even simpler: K ≤ padicValNat p (p*K)!
      have hle : K ≤ padicValNat p (p * K).factorial := by
        have hrec : ∀ m : ℕ, m ≤ padicValNat p (p * m).factorial := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            have hstep : p * (m + 1) = p * m + p := by ring
            have hle1 : p * m + 1 ≤ p * (m + 1) := by have := hp.pos; omega
            have hdvd1 : (p * m).factorial * (p * (m + 1)) ∣ (p * (m + 1)).factorial := by
              have hfac_dvd : (p * m).factorial ∣ (p * (m + 1) - 1).factorial :=
                Nat.factorial_dvd_factorial (by have := hp.pos; omega)
              have hlast : (p * (m + 1)).factorial = (p * (m + 1)) * (p * (m + 1) - 1).factorial := by
                have hpos : 0 < p * (m + 1) := by have := hp.pos; positivity
                have h1 : p * (m + 1) = (p * (m + 1) - 1) + 1 := (Nat.sub_add_cancel hpos).symm
                conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
              rw [hlast, mul_comm (p * m).factorial]
              exact mul_dvd_mul_left _ hfac_dvd
            have hne : (p * (m + 1)).factorial ≠ 0 := Nat.factorial_ne_zero _
            have hle_val : padicValNat p ((p * m).factorial * (p * (m + 1))) ≤
                padicValNat p (p * (m + 1)).factorial :=
              (padicValNat_dvd_iff_le hne).mp (dvd_trans pow_padicValNat_dvd hdvd1)
            have hne1 : (p * m).factorial ≠ 0 := Nat.factorial_ne_zero _
            have hne2 : p * (m + 1) ≠ 0 := by have := hp.ne_zero; positivity
            have hval_mul : padicValNat p ((p * m).factorial * (p * (m + 1))) =
                padicValNat p (p * m).factorial + padicValNat p (p * (m + 1)) :=
              padicValNat.mul hne1 hne2
            have hval_p : 1 ≤ padicValNat p (p * (m + 1)) := by
              rw [padicValNat.mul hp.ne_zero (Nat.succ_ne_zero m), padicValNat.self hp.one_lt]
              omega
            omega
        exact hrec K
      have hne : (p * K).factorial ≠ 0 := Nat.factorial_ne_zero _
      exact (padicValNat_dvd_iff_le hne).mpr hle
    exact dvd_trans h1 (Nat.factorial_dvd_factorial hN)
  have hnorm_le : ‖((N.factorial : ℕ) : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ K := by
    have hnorm_pK : ‖(((p ^ K : ℕ) : ℚ_[p]))‖ = ((p : ℝ)⁻¹) ^ K := by
      push_cast
      rw [norm_pow, Padic.norm_p]
    rcases hdiv with ⟨q, hq⟩
    rw [hq]
    push_cast
    rw [norm_mul, norm_pow, Padic.norm_p]
    have hq_le : ‖(q : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (q : ℤ)
    calc ((p : ℝ)⁻¹) ^ K * ‖(q : ℚ_[p])‖
        ≤ ((p : ℝ)⁻¹) ^ K * 1 := mul_le_mul_of_nonneg_left hq_le (by positivity)
      _ = ((p : ℝ)⁻¹) ^ K := mul_one _
  have hKε : ((p : ℝ)⁻¹) ^ K < ε := by
    have := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  exact lt_of_le_of_lt hnorm_le hKε

theorem solution :
    ∀ (p : ℕ) [Fact p.Prime],
      Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p]))
          Filter.atTop (nhds (-1)) ∧
        Filter.Tendsto
          (fun N : ℕ => ∑ n ∈ Finset.range N, ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p]))
          Filter.atTop (nhds 1) := by
  intro p _
  have hfac := tendsto_factorial_padic_zero p
  refine ⟨?_, ?_⟩
  · have hrew : (fun N : ℕ => ∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p])) =
        fun N => ((N.factorial : ℕ) : ℚ_[p]) - 1 := by
      ext N; exact sum_mul_factorial p N
    rw [hrew]
    simpa using hfac.sub tendsto_const_nhds
  · -- Shift by 1 using tendsto_add_atTop_iff_nat!
    rw [← tendsto_add_atTop_iff_nat 1]
    have hrew : (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
        ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p])) =
        fun N : ℕ => 1 + (N : ℚ_[p]) * ((Nat.factorial (N + 1) : ℕ) : ℚ_[p]) := by
      ext N
      rw [sum_factorial_sq_add_one p N]
      push_cast; rfl
    rw [hrew]
    have hprod0 : Tendsto (fun N : ℕ => (N : ℚ_[p]) * ((Nat.factorial (N + 1) : ℕ) : ℚ_[p]))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hfac1 : Tendsto (fun N : ℕ => ((Nat.factorial (N + 1) : ℕ) : ℚ_[p])) atTop (𝓝 0) :=
        hfac.comp (tendsto_add_atTop_nat 1)
      rw [Metric.tendsto_atTop] at hfac1
      obtain ⟨M, hM⟩ := hfac1 ε hε
      refine ⟨M, fun N hN => ?_⟩
      rw [dist_zero_right, norm_mul]
      have hN1 : ‖(N : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (N : ℤ)
      have hlt : ‖((Nat.factorial (N + 1) : ℕ) : ℚ_[p])‖ < ε := by
        simpa [dist_zero_right] using hM N hN
      calc ‖(N : ℚ_[p])‖ * ‖((Nat.factorial (N + 1) : ℕ) : ℚ_[p])‖
          ≤ 1 * ‖((Nat.factorial (N + 1) : ℕ) : ℚ_[p])‖ :=
            mul_le_mul_of_nonneg_right hN1 (norm_nonneg _)
        _ < ε := by linarith
    simpa using tendsto_const_nhds.add hprod0

end OMA.P_mo_415025

theorem OMA.solution : type_of% @OMA.S_mo_415025.main :=
  OMA.P_mo_415025.solution
