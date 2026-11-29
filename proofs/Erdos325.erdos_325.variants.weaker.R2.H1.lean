import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R2
import Mathlib

namespace E325Bridge

open Filter

theorem key (x y : ℝ) (j k : ℕ) (hj : 0 < j) (hk : 0 < k) (hx : 1 ≤ x) (hy : 0 ≤ y)
    (h : x ^ (3 * j) ≤ y ^ (j * k) * x ^ k) :
    x ^ ((3 / k : ℝ) - 1 / j) ≤ y := by
  have hx0 : 0 < x := by linarith
  have hjr : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hkr : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : x ^ ((3 * j : ℝ) - k) ≤ y ^ (j * k) := by
    rw [Real.rpow_sub hx0, div_le_iff₀ (Real.rpow_pos_of_pos hx0 _), Real.rpow_natCast]
    have : x ^ (3 * j : ℝ) = x ^ (3 * j) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [this]; exact h
  have h2 : (x ^ ((3 * j : ℝ) - k)) ^ (((j * k : ℕ) : ℝ)⁻¹) ≤ (y ^ (j * k)) ^ (((j * k : ℕ) : ℝ)⁻¹) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) h1 (by positivity)
  rw [Real.pow_rpow_inv_natCast hy (by positivity), ← Real.rpow_mul hx0.le] at h2
  have he : ((3 * j : ℝ) - k) * (((j * k : ℕ) : ℝ)⁻¹) = (3 / k : ℝ) - 1 / j := by
    push_cast
    field_simp
  rw [he] at h2
  exact h2

theorem bridge (f : ℕ → ℕ) (k : ℕ) (hk : 0 < k)
    (h : ∀ j : ℕ, 0 < j → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
      x ^ (3 * j) ≤ C ^ (j * k) * f x ^ (j * k) * x ^ k)
    (ε : ℝ) (hε : 0 < ε) :
    (fun x : ℕ => (x : ℝ) ^ ((3 / k : ℝ) - ε)) =O[atTop] (fun x => (f x : ℝ)) := by
  obtain ⟨j0, hj0⟩ := exists_nat_ge (1 / ε)
  have hj : 0 < j0 + 1 := Nat.succ_pos _
  obtain ⟨C, N, hCN⟩ := h (j0 + 1) hj
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with x hx
  have hxN : N ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx1r : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hnat := hCN x hxN
  have hreal : (x : ℝ) ^ (3 * (j0 + 1)) ≤ ((C : ℝ) * (f x : ℝ)) ^ ((j0 + 1) * k) * (x : ℝ) ^ k := by
    rw [mul_pow]; exact_mod_cast hnat
  have hkey := key (x : ℝ) ((C : ℝ) * (f x : ℝ)) (j0 + 1) k hj hk hx1r (by positivity) hreal
  have hjle : (1 : ℝ) / ((j0 + 1 : ℕ) : ℝ) ≤ ε := by
    have hepos : 0 < 1 / ε := by positivity
    have hj1 : (1 : ℝ) / ε ≤ ((j0 + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε] at hj1
    linarith
  have hmono : (x : ℝ) ^ ((3 / k : ℝ) - ε) ≤ (x : ℝ) ^ ((3 / k : ℝ) - 1 / ((j0 + 1 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx1r (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.norm_of_nonneg (by positivity)]
  exact hmono.trans hkey

end E325Bridge

theorem OMA.solution : OMA.R_Erdos325_erdos_325_variants_weaker_R2.H1 := by
  intro h ε hε k hk
  exact E325Bridge.bridge (Erdos325.cardIsSumThreePowerBelow k) k (by omega) (h k hk) ε hε
