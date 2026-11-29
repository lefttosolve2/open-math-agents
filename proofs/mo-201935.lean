import OMAStatements.S_mo_201935

private theorem square_scaled (a b c g : ℕ) (hg : 0 < g) :
    IsSquare (((g * a) * (g * b) : ℕ) : ZMod ((g * c) ^ 2)) ↔
    IsSquare ((a * b : ℕ) : ZMod (c ^ 2)) := by
  have convertSquare (x m : ℕ) :
      IsSquare (x : ZMod m) ↔ ∃ z : ℤ, (x : ℤ) ≡ z ^ 2 [ZMOD (m : ℤ)] := by
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨t, rfl⟩ := ZMod.intCast_surjective z
      refine ⟨t, (ZMod.intCast_eq_intCast_iff ..).mp ?_⟩
      push_cast
      simpa [pow_two] using hz
    · rintro ⟨z, hz⟩
      refine ⟨(z : ZMod m), ?_⟩
      simpa [pow_two] using (ZMod.intCast_eq_intCast_iff ..).mpr hz
  rw [convertSquare, convertSquare]
  push_cast
  have hg' : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  constructor
  · rintro ⟨z, hz⟩
    have hh : (g : ℤ) ^ 2 ∣ z ^ 2 := by
      have hdiv : (g : ℤ) ^ 2 ∣ ((g : ℤ) * a) * (g * b) := by
        rw [show ((g : ℤ) * a) * (g * b) = (g : ℤ) ^ 2 * (a * b) by ring]
        exact dvd_mul_right _ _
      simpa only [sub_add_cancel] using
        dvd_add (dvd_trans (by rw [mul_pow]; exact dvd_mul_right _ _) hz.dvd) hdiv
    obtain ⟨w, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hh
    refine ⟨w, Int.ModEq.mul_left_cancel' (pow_ne_zero 2 hg') ?_⟩
    convert hz using 1 <;> ring
  · rintro ⟨z, hz⟩
    refine ⟨(g : ℤ) * z, ?_⟩
    convert hz.mul_left' (c := (g : ℤ) ^ 2) using 1 <;> ring

private theorem square_primitive (a b c : ℕ) (hp : PythagoreanTriple (a : ℤ) b c)
    (hab : a.Coprime b) :
    IsSquare ((a * b : ℕ) : ZMod (c ^ 2)) ↔ IsSquare (2 : ZMod (c ^ 2)) := by
  have hcop : Int.gcd (a : ℤ) (b : ℤ) = 1 := by simpa using hab
  have ha : a.Coprime c := by
    simpa using hp.symm.coprime_of_coprime (by rwa [Int.gcd_comm])
  have hb : b.Coprime c := by simpa using hp.coprime_of_coprime hcop
  have hc : c % 2 = 1 := by
    have h := congrArg (fun x : ℤ => x % 2) hp.eq
    change ((a : ℤ) * a + (b : ℤ) * b) % 2 = ((c : ℤ) * c) % 2 at h
    rw [Int.add_emod, Int.mul_emod (a : ℤ) a, Int.mul_emod (b : ℤ) b,
      Int.mul_emod (c : ℤ) c] at h
    have hc' : (c : ℤ) % 2 = 1 := by
      rcases hp.even_odd_of_coprime hcop with hpar | hpar <;>
        norm_num [hpar.1, hpar.2] at h <;>
        rcases Int.emod_two_eq_zero_or_one (c : ℤ) with hz | hz
      all_goals first | exact hz | rw [hz] at h; norm_num at h
    exact_mod_cast hc'
  let R := ZMod (c ^ 2)
  have hu : IsUnit ((a * b : ℕ) : R) := by
    rw [ZMod.isUnit_iff_coprime]
    exact (ha.pow_right 2).mul_left (hb.pow_right 2)
  have htwo : IsUnit (2 : R) := by
    change IsUnit ((2 : ℕ) : ZMod (c ^ 2))
    rw [ZMod.isUnit_iff_coprime]
    exact (show Nat.Coprime 2 c from by simpa [Nat.prime_two.coprime_iff_not_dvd,
      Nat.dvd_iff_mod_eq_zero, hc]).pow_right 2
  have hs : (2 : R) * ((a * b : ℕ) : R) = ((a : R) + (b : R)) ^ 2 := by
    have hp' : (a : R) ^ 2 + (b : R) ^ 2 = 0 := by
      have heq : a ^ 2 + b ^ 2 = c ^ 2 := by
        exact_mod_cast (show (a : ℤ)^2 + (b : ℤ)^2 = (c : ℤ)^2 by simpa [pow_two] using hp.eq)
      rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_add, heq]
      exact ZMod.natCast_self (c ^ 2)
    rw [Nat.cast_mul]
    linear_combination -hp'
  have both : IsSquare ((2 : R) * ((a * b : ℕ) : R)) := by
    exact ⟨(a : R) + (b : R), hs.trans (pow_two _)⟩
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨u, hu⟩ := hu
    have hzunit : IsUnit z := by
      apply isUnit_of_mul_isUnit_left
      rw [← hz]
      exact ⟨u, hu⟩
    obtain ⟨v, rfl⟩ := hzunit
    obtain ⟨w, hw⟩ := both
    refine ⟨w * (↑v⁻¹ : R), ?_⟩
    calc
      (2 : R) = ((2 : R) * ((a * b : ℕ) : R)) * ((↑v⁻¹ : R) * ↑v⁻¹) := by
        rw [hz]
        simp [mul_assoc, mul_left_comm, mul_comm]
      _ = _ := by rw [hw]; ring
  · rintro ⟨z, hz⟩
    have hzunit : IsUnit z := by
      apply isUnit_of_mul_isUnit_left
      rwa [← hz]
    obtain ⟨v, rfl⟩ := hzunit
    obtain ⟨w, hw⟩ := both
    refine ⟨w * (↑v⁻¹ : R), ?_⟩
    calc
      ((a * b : ℕ) : R) = ((2 : R) * ((a * b : ℕ) : R)) * ((↑v⁻¹ : R) * ↑v⁻¹) := by
        rw [hz]
        simp [mul_assoc, mul_left_comm, mul_comm]
      _ = _ := by rw [hw]; ring

theorem OMA.solution : type_of% @OMA.S_mo_201935.main := by
  intro a b c h
  by_cases hc : c = 0
  · subst c
    have ha : a = 0 := by nlinarith
    simp [ha]
  have hg : 0 < a.gcd b := by
    by_contra! hg
    obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.mp (by omega : a.gcd b = 0)
    simp at h
    exact hc (by nlinarith)
  have hpy : PythagoreanTriple (a : ℤ) b c := by
    unfold PythagoreanTriple
    exact_mod_cast (by simpa [pow_two] using h : a * a + b * b = c * c)
  let g := a.gcd b
  have ha : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hb : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hc' : g * (c / g) = c := Nat.mul_div_cancel' (by
    exact_mod_cast hpy.gcd_dvd)
  have hprim : PythagoreanTriple (↑(a / g) : ℤ) (↑(b / g)) (↑(c / g)) := by
    simpa [g, Int.natCast_ediv] using hpy.normalize
  have hab : (a / g).Coprime (b / g) := Nat.coprime_div_gcd_div_gcd hg
  rw [or_iff_right hc, ← square_primitive _ _ _ hprim hab]
  have e := square_scaled (a / g) (b / g) (c / g) g hg
  simp only [ha, hb] at e
  exact congrArg (fun m : ℕ => IsSquare ((a * b : ℕ) : ZMod (m ^ 2))) hc' ▸ e
