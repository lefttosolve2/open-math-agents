import OMAStatements.S_mo_104399
import Mathlib

-- p^k divides (k p)!, hence n! for n >= k p, so the p-adic norm of n! is at most p^(-k).
-- The terms tend to 0, and in the complete nonarchimedean field Q_p this makes the series
-- summable.

namespace OMA.P_mo_104399

theorem pow_dvd_fact (p k : ℕ) (hp : 0 < p) : p ^ k ∣ (k * p).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (k * p).factorial * p.factorial ∣ (k * p + p).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial_add _ _
    have h2 : p ∣ p.factorial := Nat.dvd_factorial hp le_rfl
    rw [pow_succ, show (k + 1) * p = k * p + p by ring]
    exact (Nat.mul_dvd_mul ih h2).trans h1

theorem tendsto_terms (p : ℕ) [Fact p.Prime] :
    Filter.Tendsto (fun n : ℕ => (-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p])) Filter.atTop (nhds 0) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Filter.Tendsto (fun k : ℕ => ((p : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨k * p, fun n hn => ?_⟩
  rw [dist_zero_right, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hdvd : p ^ k ∣ n.factorial :=
    (pow_dvd_fact p k hp0).trans (Nat.factorial_dvd_factorial hn)
  have hle := (Padic.norm_int_le_pow_iff_dvd (p := p) (n.factorial : ℤ) k).mpr
    (by exact_mod_cast hdvd)
  have e : ((n.factorial : ℤ) : ℚ_[p]) = (n.factorial : ℚ_[p]) := by norm_cast
  rw [e] at hle
  have e2 : (p : ℝ) ^ (-(k : ℤ)) = ((p : ℝ)⁻¹) ^ k := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [e2] at hle
  exact lt_of_le_of_lt hle hk

end OMA.P_mo_104399

theorem OMA.solution : type_of% @OMA.S_mo_104399.main := by
  intro p _
  have hs : Summable (fun n : ℕ => (-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p])) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop]
    exact OMA.P_mo_104399.tendsto_terms p
  exact ⟨_, hs.hasSum⟩
