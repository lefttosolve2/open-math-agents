import OMAStatements.S_mo_203851

open Complex OMA.S_mo_203851

theorem OMA.solution : type_of% @OMA.S_mo_203851.main := by
  intro s h1 h2 hζs hζ1s hcos
  have hs1 : s ≠ 1 := by simpa using h2 0
  have h1s_neg : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := by
    intro n hn
    apply h2 n
    linear_combination -hn
  have h1s_one : 1 - s ≠ 1 := by
    intro h
    apply h1 0
    linear_combination -h
  have hfe_s : riemannZeta (1 - s) =
      2 * (2 * (Real.pi : ℂ)) ^ (-s) * Gamma s *
        Complex.cos ((Real.pi : ℂ) * s / 2) * riemannZeta s :=
    riemannZeta_one_sub h1 hs1
  have hfe_1s_raw : riemannZeta (1 - (1 - s)) =
      2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Gamma (1 - s) *
        Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) * riemannZeta (1 - s) :=
    riemannZeta_one_sub h1s_neg h1s_one
  have hcos_sin : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) =
      Complex.sin ((Real.pi : ℂ) * s / 2) := by
    have harg : (Real.pi : ℂ) * (1 - s) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 := by
      ring
    rw [harg, Complex.cos_pi_div_two_sub]
  have hfe_1s : riemannZeta s =
      2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Gamma (1 - s) *
        Complex.sin ((Real.pi : ℂ) * s / 2) * riemannZeta (1 - s) := by
    simpa [sub_sub_cancel, hcos_sin] using hfe_1s_raw
  have hcpow_split : ∀ w : ℂ,
      (2 * (Real.pi : ℂ)) ^ w = (2 : ℂ) ^ w * (Real.pi : ℂ) ^ w := by
    intro w
    have := Complex.mul_cpow_ofReal_nonneg (a := (2 : ℝ)) (b := Real.pi)
      (by positivity) (by positivity) w
    simpa using this
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hid1 : riemannZeta s / riemannZeta (1 - s) =
      (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
        Gamma (1 - s) := by
    rw [div_eq_iff hζ1s, hfe_1s, show -(1 - s) = s - 1 by ring, hcpow_split (s - 1)]
    have h2pow : (2 : ℂ) * (2 : ℂ) ^ (s - 1) = (2 : ℂ) ^ s := by
      calc (2 : ℂ) * (2 : ℂ) ^ (s - 1)
          = (2 : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ (s - 1) := by rw [Complex.cpow_one]
        _ = (2 : ℂ) ^ (1 + (s - 1)) := (Complex.cpow_add 1 (s - 1) h2_ne).symm
        _ = (2 : ℂ) ^ s := by congr 1; ring
    calc 2 * ((2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1)) * Gamma (1 - s) *
          Complex.sin ((Real.pi : ℂ) * s / 2) * riemannZeta (1 - s)
        = (2 * (2 : ℂ) ^ (s - 1)) * (Real.pi : ℂ) ^ (s - 1) *
            Complex.sin ((Real.pi : ℂ) * s / 2) * Gamma (1 - s) * riemannZeta (1 - s) := by ring
      _ = (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) *
            Complex.sin ((Real.pi : ℂ) * s / 2) * Gamma (1 - s) * riemannZeta (1 - s) := by
          rw [h2pow]
  have hid2 : riemannZeta (1 - s) / riemannZeta s =
      (2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (-s) * Complex.cos ((Real.pi : ℂ) * s / 2) *
        Gamma s := by
    rw [div_eq_iff hζs, hfe_s, hcpow_split (-s)]
    have h2pow : (2 : ℂ) * (2 : ℂ) ^ (-s) = (2 : ℂ) ^ (1 - s) := by
      calc (2 : ℂ) * (2 : ℂ) ^ (-s)
          = (2 : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ (-s) := by rw [Complex.cpow_one]
        _ = (2 : ℂ) ^ (1 + -s) := (Complex.cpow_add 1 (-s) h2_ne).symm
        _ = (2 : ℂ) ^ (1 - s) := by rw [sub_eq_add_neg]
    calc 2 * ((2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s)) * Gamma s *
          Complex.cos ((Real.pi : ℂ) * s / 2) * riemannZeta s
        = (2 * (2 : ℂ) ^ (-s)) * (Real.pi : ℂ) ^ (-s) *
            Complex.cos ((Real.pi : ℂ) * s / 2) * Gamma s * riemannZeta s := by ring
      _ = (2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (-s) *
            Complex.cos ((Real.pi : ℂ) * s / 2) * Gamma s * riemannZeta s := by
          rw [h2pow]
  have hid3 : Psi s / Psi (1 - s) = Complex.tan ((Real.pi : ℂ) * s / 2) := by
    have hpsi_s : 2 * Complex.cos ((Real.pi : ℂ) * s / 2) * Psi s =
        riemannZeta s * riemannZeta (1 - s) := by
      rw [Psi, hfe_s]
      ring
    have hpsi_1s : 2 * Complex.sin ((Real.pi : ℂ) * s / 2) * Psi (1 - s) =
        riemannZeta s * riemannZeta (1 - s) := by
      rw [Psi, hfe_1s]
      ring
    have hPsi1s_ne : Psi (1 - s) ≠ 0 := by
      intro h0
      have hprod : riemannZeta s * riemannZeta (1 - s) = 0 := by
        rw [← hpsi_1s, h0, mul_zero]
      exact mul_ne_zero hζs hζ1s hprod
    rw [Complex.tan_eq_sin_div_cos, div_eq_div_iff hPsi1s_ne hcos]
    have h2eq : 2 * (Psi s * Complex.cos ((Real.pi : ℂ) * s / 2)) =
        2 * (Complex.sin ((Real.pi : ℂ) * s / 2) * Psi (1 - s)) := by
      calc 2 * (Psi s * Complex.cos ((Real.pi : ℂ) * s / 2))
          = 2 * Complex.cos ((Real.pi : ℂ) * s / 2) * Psi s := by ring
        _ = riemannZeta s * riemannZeta (1 - s) := hpsi_s
        _ = 2 * Complex.sin ((Real.pi : ℂ) * s / 2) * Psi (1 - s) := hpsi_1s.symm
        _ = 2 * (Complex.sin ((Real.pi : ℂ) * s / 2) * Psi (1 - s)) := by ring
    exact mul_left_cancel₀ h2_ne h2eq
  exact ⟨hid1, hid2, hid3⟩
