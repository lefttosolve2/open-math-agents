import OMAStatements.S_mo_208147

-- Adapted from the Apache-2.0 open batch PR #185578 by xor2k.

theorem OMA.solution : type_of% @OMA.S_mo_208147.main := by
  intro a b n
  constructor
  · rintro ⟨x, y, hxy⟩
    have hd1 : (a.gcd b : ℤ) ∣ a := Int.gcd_dvd_left a b
    have hd2 : (a.gcd b : ℤ) ∣ b := Int.gcd_dvd_right a b
    have hd : (a.gcd b : ℤ) ∣ (n : ℤ) := by
      rw [← hxy]
      exact dvd_add (dvd_mul_of_dvd_left hd1 x) (dvd_mul_of_dvd_left hd2 y)
    exact Int.ofNat_dvd.mp hd
  · rintro ⟨k, hk⟩
    refine ⟨a.gcdA b * (k : ℤ), a.gcdB b * (k : ℤ), ?_⟩
    have hbez : (a.gcd b : ℤ) = a * a.gcdA b + b * a.gcdB b := Int.gcd_eq_gcd_ab a b
    have hnk : (n : ℤ) = (a.gcd b : ℤ) * (k : ℤ) := by exact_mod_cast hk
    rw [hnk, hbez]
    ring
