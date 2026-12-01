import OMAReductions.R_Erdos714_erdos_714_R2
import Mathlib

open Filter SimpleGraph

theorem OMA.solution : OMA.R_Erdos714_erdos_714_R2.H1 := by
  intro hcore r hr
  obtain ⟨C, N, hC, hb⟩ := hcore r hr
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hrR : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  refine ⟨1 / (C : ℝ), by positivity, ?_⟩
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hE0 : (0 : ℝ) ≤
      (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) := Nat.cast_nonneg _
  have hc : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e : ((1 / (C : ℝ)) * (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ))) ^ r =
      (n : ℝ) ^ (2 * r - 1) / (C : ℝ) ^ r := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ))), ← Real.rpow_mul hn0]
    have h1 : ((2 : ℝ) - 1 / (r : ℝ)) * (r : ℝ) = ((2 * r - 1 : ℕ) : ℝ) := by
      rw [hc]; field_simp
    rw [h1, Real.rpow_natCast, div_pow, one_pow]
    ring
  have hb' : (n : ℝ) ^ (2 * r - 1) ≤ (C : ℝ) ^ r *
      (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) ^ r := by
    exact_mod_cast hb n hn
  by_contra hlt
  push_neg at hlt
  have h2 := pow_lt_pow_left₀ hlt hE0 (by omega : r ≠ 0)
  rw [e, lt_div_iff₀ (by positivity)] at h2
  nlinarith [h2, hb']
