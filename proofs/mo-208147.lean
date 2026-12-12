import OMAStatements.S_mo_208147

open OMA.S_mo_208147

theorem OMA.solution : type_of% @OMA.S_mo_208147.main := by
  intro a b n
  constructor
  · rintro ⟨x, y, hxy⟩
    have hd : (a.gcd b : ℤ) ∣ (n : ℤ) := by
      rw [← hxy]
      exact dvd_add
        (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) x)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) y)
    exact_mod_cast hd
  · intro h
    rcases h with ⟨k, hk⟩
    refine ⟨Int.gcdA a b * (k : ℤ), Int.gcdB a b * (k : ℤ), ?_⟩
    have hb : a * Int.gcdA a b + b * Int.gcdB a b = (a.gcd b : ℤ) :=
      (Int.gcd_eq_gcd_ab a b).symm
    calc
      a * (Int.gcdA a b * (k : ℤ)) + b * (Int.gcdB a b * (k : ℤ))
          = (a * Int.gcdA a b + b * Int.gcdB a b) * (k : ℤ) := by ring
      _ = (a.gcd b : ℤ) * (k : ℤ) := by rw [hb]
      _ = (n : ℤ) := by exact_mod_cast hk.symm
