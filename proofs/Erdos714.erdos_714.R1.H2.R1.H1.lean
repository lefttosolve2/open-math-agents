import OMAReductions.R_Erdos714_erdos_714_R1_H2_R1

/-!
Bridge for Erdős 714, step R1.H2.R1: the natural-number power bound
`n ^ (2r - 1) ≤ C * ex(n; K_{r,r}) ^ r` (for `n ≥ N`) implies the real bound
`c * n ^ (2 - 1/r) ≤ ex(n; K_{r,r})` eventually, with `c = 1 / C`.
Writing `x = n ^ (2 - 1/r)`, we have `x ^ r = n ^ (2r - 1) ≤ C * E ^ r ≤ (C * E) ^ r`
since `C ≥ 1`, so `x ≤ C * E` by monotonicity of `r`-th powers.
-/

namespace OMAErdos714Bridge

open Filter SimpleGraph

lemma key (r C n : ℕ) (E : ℝ) (hr : 4 ≤ r) (hC : 1 ≤ C) (hE : 0 ≤ E)
    (h : ((n : ℝ)) ^ (2 * r - 1) ≤ (C : ℝ) * E ^ r) :
    (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) ≤ (C : ℝ) * E := by
  set x := (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hxr : x ^ r = (n : ℝ) ^ (2 * r - 1) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hCr : (C : ℝ) ≤ (C : ℝ) ^ r := by
    calc (C : ℝ) = (C : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (C : ℝ) ^ r := pow_le_pow_right₀ hC1 (by omega)
  by_contra hlt
  push Not at hlt
  have h1 : ((C : ℝ) * E) ^ r < x ^ r :=
    pow_lt_pow_left₀ hlt (by positivity) (by omega)
  have h2 : (C : ℝ) * E ^ r ≤ ((C : ℝ) * E) ^ r := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hCr (by positivity)
  linarith

end OMAErdos714Bridge

theorem OMA.solution : OMA.R_Erdos714_erdos_714_R1_H2_R1.H1 := by
  intro h r hr
  obtain ⟨C, N, hC, hN⟩ := h r hr
  have hC0 : (0 : ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  refine ⟨1 / (C : ℝ), by positivity, Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩⟩
  have hnat := hN n hn
  have hreal : ((n : ℝ)) ^ (2 * r - 1) ≤ (C : ℝ) *
      ((SimpleGraph.extremalNumber n
        (completeBipartiteGraph (Fin r) (Fin r)) : ℕ) : ℝ) ^ r := by
    exact_mod_cast hnat
  have hk := OMAErdos714Bridge.key r C n _ hr hC (Nat.cast_nonneg _) hreal
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC0]
  linarith
