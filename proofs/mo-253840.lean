import OMAStatements.S_mo_253840
import Mathlib

/-!
# MO 253840: pointwise bound on the Pareto-sum integrand
Source: https://mathoverflow.net/questions/253840
AI-assisted (Claude). Credit: @timlantin

Elementary monotonicity: each y_i ≥ 1 gives S = ∑ y ≥ k, so
(1/(1+S))^(α/2) ≤ (1/(1+k))^(α/2); the (k+1)-th powers compare and
taking reciprocals reverses the inequality. The upper bound is 1 ≤ 1 + t.
-/

namespace OMA.P253840

theorem sum_ge (k : ℕ) (y : Fin k → ℝ) (hy : ∀ i, 1 ≤ y i) :
    (k : ℝ) ≤ ∑ i : Fin k, y i := by
  calc (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
    _ ≤ ∑ i : Fin k, y i := Finset.sum_le_sum (fun i _ => hy i)

theorem bound (k : ℕ) (alpha : ℝ) (y : Fin k → ℝ) (ha : 0 < alpha)
    (hy : ∀ i, 1 ≤ y i) :
    1 / (1 + (1 / (1 + (k : ℝ))) ^ (alpha / 2)) ^ (k + 1)
        ≤ 1 / (1 + (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2)) ^ (k + 1)
      ∧ 1 / (1 + (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2)) ^ (k + 1) ≤ 1 := by
  have hS := sum_ge k y hy
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk : (0 : ℝ) < 1 + (k : ℝ) := by linarith
  have hSpos : (0 : ℝ) < 1 + ∑ i : Fin k, y i := by linarith
  have h1 : 1 / (1 + ∑ i : Fin k, y i) ≤ 1 / (1 + (k : ℝ)) :=
    one_div_le_one_div_of_le hk (by linarith)
  have h0 : (0 : ℝ) ≤ 1 / (1 + ∑ i : Fin k, y i) := le_of_lt (one_div_pos.mpr hSpos)
  have ht : (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2)
      ≤ (1 / (1 + (k : ℝ))) ^ (alpha / 2) :=
    Real.rpow_le_rpow h0 h1 (by linarith)
  have htS : (0 : ℝ) ≤ (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2) :=
    Real.rpow_nonneg h0 _
  have hone : (1 : ℝ) ≤ 1 + (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2) := by linarith
  have hpow1 : (1 : ℝ) ≤ (1 + (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2)) ^ (k + 1) :=
    one_le_pow₀ hone
  have hpow : (1 + (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2)) ^ (k + 1)
      ≤ (1 + (1 / (1 + (k : ℝ))) ^ (alpha / 2)) ^ (k + 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  refine ⟨one_div_le_one_div_of_le (by linarith) hpow, ?_⟩
  rw [div_le_one (by linarith)]
  exact hpow1

end OMA.P253840

theorem OMA.solution : type_of% @OMA.S_mo_253840.main := by
  intro k alpha y ha hy
  exact OMA.P253840.bound k alpha y ha hy
