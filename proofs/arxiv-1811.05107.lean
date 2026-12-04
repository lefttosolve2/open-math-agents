import OMAStatements.S_arxiv_1811_05107
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05107.main := by
  intro K _ _ P Y h0 h
  have key : ∀ n, coeff (n+1) Y = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hc := congrArg (coeff n) h
      have hZ : ∀ i ≤ n, coeff i (Y - C P) = 0 := by
        intro i hi
        rcases i with _ | k
        · rw [map_sub, h0, coeff_C]
          simp
        · simp [ih k (by omega)]
      have hR : coeff n (C X * ((Y - C P) * OMA.S_arxiv_1811_05107.spectralDerivative Y)) = 0 := by
        rw [coeff_C_mul, coeff_mul, Finset.sum_eq_zero]
        · simp
        intro p hp
        have hp' : p.1 + p.2 = n := by simpa using hp
        rw [hZ p.1 (by omega), zero_mul]
      have hL2 : coeff n (C (X * derivative K P) * (X * derivative (PowerSeries K) Y)) = 0 := by
        rw [coeff_C_mul]
        rcases n with _ | k
        · simp
        · rw [coeff_succ_X_mul, coeff_derivative, ih k (by omega)]
          simp
      rw [map_sub, hR, hL2, sub_zero, coeff_derivative] at hc
      have hne : (n : PowerSeries K) + 1 ≠ 0 := by
        intro hz
        have h1 := congrArg (constantCoeff (R := K)) hz
        rw [map_add, map_one, map_natCast, map_zero] at h1
        exact Nat.cast_add_one_ne_zero n h1
      exact (mul_eq_zero.mp hc).resolve_right hne
  ext n : 1
  rcases n with _ | k
  · rw [coeff_C]
    simpa using h0
  · simp [key k]
