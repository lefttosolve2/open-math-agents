import OMAReductions.R_Erdos325_erdos_325_R2
import Mathlib

/-! Step H1 of Erdos325.erdos_325.R2: the integer bound x ^ 3 ≤ C ^ k * g x ^ k gives
x ^ (3 / k) ≤ C * g x, by comparing k-th powers of nonnegative reals. -/

namespace E325R2H1

lemma bridge (g : ℕ → ℕ) (k C N : ℕ) (hk : 3 ≤ k)
    (h : ∀ x : ℕ, N ≤ x → x ^ 3 ≤ C ^ k * g x ^ k) :
    (fun x : ℕ => (x : ℝ) ^ (3 / k : ℝ)) =O[Filter.atTop] (fun x : ℕ => (g x : ℝ)) := by
  have hk0 : k ≠ 0 := by omega
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop N] with x hx
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h1 : ((x : ℝ) ^ (3 / k : ℝ)) ^ k = (x : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, div_mul_cancel₀ _ hkr]
    exact_mod_cast Real.rpow_natCast (x : ℝ) 3
  have h2 : ((x : ℝ) ^ 3) ≤ ((C : ℝ) * (g x : ℝ)) ^ k := by
    rw [mul_pow]
    exact_mod_cast h x hx
  have h3 : (0 : ℝ) ≤ (C : ℝ) * (g x : ℝ) := by positivity
  exact le_of_pow_le_pow_left₀ hk0 h3 (h1.le.trans h2)

end E325R2H1

theorem OMA.solution : OMA.R_Erdos325_erdos_325_R2.H1 := by
  intro h k hk
  obtain ⟨C, N, hCN⟩ := h k hk
  exact E325R2H1.bridge (fun x => Erdos325.cardIsSumThreePowerBelow k x) k C N hk hCN
