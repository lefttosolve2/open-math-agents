import OMAReductions.R_Erdos323_erdos_323_parts_ii_R2
import Mathlib

/-! Step H1 of Erdos323.erdos_323.parts.ii.R2: the integer bound x ^ m ≤ C ^ k * g x ^ k gives
x ^ (m / k) ≤ C * g x, by comparing k-th powers of nonnegative reals. -/

namespace E323iiR2H1

lemma bridge (g : ℕ → ℕ) (k m C N : ℕ) (hk0 : k ≠ 0)
    (h : ∀ x : ℕ, N ≤ x → x ^ m ≤ C ^ k * g x ^ k) :
    (fun x : ℕ => (x : ℝ) ^ ((m : ℝ) / (k : ℝ))) =O[Filter.atTop] (fun x : ℕ => (g x : ℝ)) := by
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop N] with x hx
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h1 : ((x : ℝ) ^ ((m : ℝ) / (k : ℝ))) ^ k = (x : ℝ) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, div_mul_cancel₀ _ hkr]
    exact Real.rpow_natCast (x : ℝ) m
  have h2 : ((x : ℝ) ^ m) ≤ ((C : ℝ) * (g x : ℝ)) ^ k := by
    rw [mul_pow]
    exact_mod_cast h x hx
  have h3 : (0 : ℝ) ≤ (C : ℝ) * (g x : ℝ) := by positivity
  exact le_of_pow_le_pow_left₀ hk0 h3 (h1.le.trans h2)

end E323iiR2H1

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_ii_R2.H1 := by
  intro h k m hm hmk
  obtain ⟨C, N, hCN⟩ := h k m hm hmk
  exact E323iiR2H1.bridge (fun x => Erdos323.f k m x) k m C N (by omega) hCN
