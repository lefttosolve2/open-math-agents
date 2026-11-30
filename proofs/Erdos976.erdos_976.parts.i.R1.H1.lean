import OMAReductions.R_Erdos976_erdos_976_parts_i_R1

-- Step Erdos976.erdos_976.parts.i.R1.H1: hypothesis H1 of reduction Erdos976.erdos_976.parts.i.R1
-- Credit: @shenxicao
import Mathlib

open Filter Asymptotics Polynomial

theorem OMA.solution : OMA.R_Erdos976_erdos_976_parts_i_R1.H1 := by
  intro H f hf hdeg
  obtain ⟨k, C, N₀, hk, hC, h⟩ := H f hf hdeg
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  refine ⟨1 / (k : ℝ), by positivity, ?_⟩
  refine IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hnN : N₀ ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  obtain ⟨m, hm1, hmn, p, hp, hpd, hpow⟩ := h n hnN
  have hne : ∀ x : ℕ, f.eval (x : ℤ) ≠ 0 := by
    intro x hx
    have := Polynomial.degree_eq_one_of_irreducible_of_root hf (x := (x : ℤ)) hx
    have h1 : f.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some this
    omega
  have hprod : (∏ j ∈ Finset.Icc 1 n, f.eval (j : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => hne j)
  have hdvd : (p : ℤ) ∣ ∏ j ∈ Finset.Icc 1 n, f.eval (j : ℤ) :=
    hpd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hm1, hmn⟩))
  have hdvd' : p ∣ (∏ j ∈ Finset.Icc 1 n, f.eval (j : ℤ)).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  have hpF : p ≤ Erdos976.F f n :=
    Nat.le_maxPrimeFac (Int.natAbs_ne_zero.mpr hprod) hp hdvd'
  have hpFR : (p : ℝ) ≤ Erdos976.F f n := by exact_mod_cast hpF
  have hpowR : ((n : ℝ)) ^ (k + 1) ≤ ((C : ℝ) * p) ^ k := by exact_mod_cast hpow
  have hk0 : (k : ℝ) ≠ 0 := hkR.ne'
  have hnR : (0 : ℝ) ≤ n := by positivity
  have key : (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (C : ℝ) * p := by
    have e1 : (n : ℝ) ^ (1 + 1 / (k : ℝ)) = ((n : ℝ) ^ (k + 1)) ^ ((k : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR]
      congr 1
      push_cast
      field_simp
    rw [e1]
    calc ((n : ℝ) ^ (k + 1)) ^ ((k : ℝ)⁻¹) ≤ (((C : ℝ) * p) ^ k) ^ ((k : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hpowR (by positivity)
      _ = (C : ℝ) * p := Real.pow_rpow_inv_natCast (by positivity) (by omega)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (C : ℝ) * p := key
    _ ≤ (C : ℝ) * Erdos976.F f n := mul_le_mul_of_nonneg_left hpFR hCR.le
