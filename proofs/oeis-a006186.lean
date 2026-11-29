import OMAStatements.S_oeis_a006186

/-!
# Disproof of OEIS A006186 generating function conjecture

Expanding `(X - 1) * (X ^ 2 - X - 1) = X ^ 3 - 2 * X ^ 2 + 1` in `ℤ⟦X⟧` and extracting
coefficients from the conjectured identity forces `a(n + 4) = 2 * a(n + 2) - a(n + 1)` for
`n ≥ 4`. Unrolling this recurrence up to `n = 16` gives `(a006186 20 : ℤ) = -21`, contradicting
nonnegativity of `a006186 20 : ℕ`.
-/

namespace OMA.A006186Proof

open OMA.S_oeis_a006186 PowerSeries

theorem disproof_aux : ¬ (type_of% @OMA.S_oeis_a006186.main) := by
  intro h
  set F : PowerSeries ℤ := PowerSeries.mk (fun n => (a006186 (n + 4) : ℤ))
  have hF : X ^ 3 * F - C (2 : ℤ) * (X ^ 2 * F) + F =
      1 + C (5 : ℤ) * X + C (6 : ℤ) * X ^ 2 + X ^ 3 := by
    simp only [map_ofNat]
    rw [← h]; ring
  have hc : ∀ n : ℕ,
      (if 3 ≤ n then (a006186 (n - 3 + 4) : ℤ) else 0) -
        2 * (if 2 ≤ n then (a006186 (n - 2 + 4) : ℤ) else 0) +
        (a006186 (n + 4) : ℤ) =
      (if n = 0 then 1 else 0) + 5 * (if n = 1 then 1 else 0) +
        6 * (if n = 2 then 1 else 0) + (if n = 3 then 1 else 0) := by
    intro n
    have hn := congrArg (PowerSeries.coeff n) hF
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_one, coeff_X,
      coeff_X_pow, coeff_mk, F] at hn
    exact hn
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  have h4 := hc 4; have h5 := hc 5; have h6 := hc 6; have h7 := hc 7
  have h8 := hc 8; have h9 := hc 9; have h10 := hc 10; have h11 := hc 11
  have h12 := hc 12; have h13 := hc 13; have h14 := hc 14; have h15 := hc 15
  have h16 := hc 16
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  omega

end OMA.A006186Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a006186.main) :=
  OMA.A006186Proof.disproof_aux
