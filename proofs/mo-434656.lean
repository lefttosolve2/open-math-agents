import OMAStatements.S_mo_434656

theorem OMA.solution : type_of% @OMA.S_mo_434656.main := by
  intro n s hn hs P Q h1 h2
  have m1 : (Polynomial.X ^ n + Polynomial.C s : Polynomial ℂ).Monic :=
    Polynomial.monic_X_pow_add_C s hn.ne'
  have m2 : (Polynomial.X ^ n - Polynomial.C s : Polynomial ℂ).Monic :=
    Polynomial.monic_X_pow_sub_C s hn.ne'
  have m3 : (Polynomial.X ^ (2 * n) - Polynomial.C (s ^ 2) : Polynomial ℂ).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by omega)
  have key : ∀ f : Polynomial ℂ, f.Monic → (P %ₘ f = Q %ₘ f ↔ f ∣ P - Q) := by
    intro f hf
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hf, Polynomial.sub_modByMonic, sub_eq_zero]
  rw [key _ m1] at h1
  rw [key _ m2] at h2
  rw [key _ m3]
  have h2s : (2 * s) ≠ 0 := mul_ne_zero two_ne_zero hs
  have hu : Polynomial.C (2 * s)⁻¹ * (2 * Polynomial.C s) = 1 := by
    rw [show (2 * Polynomial.C s : Polynomial ℂ) = Polynomial.C (2 * s) by
      rw [map_mul, map_ofNat], ← map_mul, inv_mul_cancel₀ h2s, map_one]
  have hcop : IsCoprime (Polynomial.X ^ n + Polynomial.C s : Polynomial ℂ)
      (Polynomial.X ^ n - Polynomial.C s) :=
    ⟨Polynomial.C (2 * s)⁻¹, -Polynomial.C (2 * s)⁻¹, by linear_combination hu⟩
  have e : (Polynomial.X ^ n + Polynomial.C s) * (Polynomial.X ^ n - Polynomial.C s) =
      (Polynomial.X ^ (2 * n) - Polynomial.C (s ^ 2) : Polynomial ℂ) := by
    rw [map_pow]; ring
  rw [← e]
  exact hcop.mul_dvd h1 h2
