import OMAStatements.S_mo_208147

theorem OMA.solution : type_of% @OMA.S_mo_208147.main := by
  intro a b n
  constructor
  · rintro ⟨x, y, h⟩
    have hd1 : (a.gcd b : ℤ) ∣ a := Int.gcd_dvd_left a b
    have hd2 : (a.gcd b : ℤ) ∣ b := Int.gcd_dvd_right a b
    have hd : (a.gcd b : ℤ) ∣ (n : ℤ) := h ▸ dvd_add (hd1.mul_right x) (hd2.mul_right y)
    exact Int.ofNat_dvd.mp hd
  · rintro ⟨k, hk⟩
    refine ⟨a.gcdA b * k, a.gcdB b * k, ?_⟩
    have hbez : (a.gcd b : ℤ) = a * a.gcdA b + b * a.gcdB b := Int.gcd_eq_gcd_ab a b
    have hn : (n : ℤ) = (a.gcd b : ℤ) * (k : ℤ) := by exact_mod_cast hk
    rw [hn, hbez]
    ring
