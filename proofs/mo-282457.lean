import OMAStatements.S_mo_282457

theorem OMA.solution : type_of% @OMA.S_mo_282457.main := by
  intro a b c r p hp ha hp6 hD
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hirr : Irreducible (p : ℤ) := hpZ.irreducible
  have h2a : ¬ (p : ℤ) ∣ 2 * a := fun hd => hp6 (dvd_trans hd ⟨3, by ring⟩)
  have h2 : ¬ (p : ℤ) ∣ 2 := fun hd => hp6 (dvd_trans hd ⟨3 * a, by ring⟩)
  have hc2a : IsCoprime (p : ℤ) (2 * a) := (Irreducible.coprime_iff_not_dvd hirr).mpr h2a
  have hc2 : IsCoprime (p : ℤ) 2 := (Irreducible.coprime_iff_not_dvd hirr).mpr h2
  obtain ⟨u, v, huv⟩ := hc2a
  refine ⟨-v * (a * r + b), ?_, ?_⟩
  · have hw : (p : ℤ) ∣ 2 * a * (-v * (a * r + b)) + a * r + b :=
      ⟨(a * r + b) * u, by linear_combination (-(a * r + b)) * huv⟩
    have h4 : (p : ℤ) ∣ (a * (-v * (a * r + b)) ^ 2 + b * (-v * (a * r + b)) + c) * (2 * (2 * a)) := by
      have : (a * (-v * (a * r + b)) ^ 2 + b * (-v * (a * r + b)) + c) * (2 * (2 * a)) =
          (2 * a * (-v * (a * r + b)) + a * r + b) *
            (2 * a * (-v * (a * r + b)) + a * r + b - 2 * a * r) +
            (a ^ 2 * r ^ 2 - (b ^ 2 - 4 * a * c)) := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_left hw _) hD
    exact (hc2.mul_right ⟨u, v, huv⟩).dvd_of_dvd_mul_right h4
  · have hw : (p : ℤ) ∣ 2 * a * (-v * (a * r + b)) + a * r + b :=
      ⟨(a * r + b) * u, by linear_combination (-(a * r + b)) * huv⟩
    have h4 : (p : ℤ) ∣ (a * (-v * (a * r + b)) ^ 2 + b * (-v * (a * r + b)) + c) * (2 * (2 * a)) := by
      have : (a * (-v * (a * r + b)) ^ 2 + b * (-v * (a * r + b)) + c) * (2 * (2 * a)) =
          (2 * a * (-v * (a * r + b)) + a * r + b) *
            (2 * a * (-v * (a * r + b)) + a * r + b - 2 * a * r) +
            (a ^ 2 * r ^ 2 - (b ^ 2 - 4 * a * c)) := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_left hw _) hD
    have hf := (hc2.mul_right ⟨u, v, huv⟩).dvd_of_dvd_mul_right h4
    have : a * (-v * (a * r + b) + r) ^ 2 + b * (-v * (a * r + b) + r) + c =
        (a * (-v * (a * r + b)) ^ 2 + b * (-v * (a * r + b)) + c) +
          r * (2 * a * (-v * (a * r + b)) + a * r + b) := by ring
    rw [this]
    exact dvd_add hf (dvd_mul_of_dvd_right hw _)
