import OMAStatements.S_mo_84152

namespace OMA.X_mo_84152

theorem pd {q : ℕ} (hq : q.Prime) {u v : ℤ} (h : (q : ℤ) ∣ u * v) : (q : ℤ) ∣ u ∨ (q : ℤ) ∣ v := by
  rw [Int.natCast_dvd, Int.natAbs_mul] at h
  rcases (hq.dvd_mul).1 h with h1 | h1
  · exact Or.inl (Int.natCast_dvd.2 h1)
  · exact Or.inr (Int.natCast_dvd.2 h1)

theorem pd2 {q : ℕ} (hq : q.Prime) {u : ℤ} (h : (q : ℤ) ∣ u ^ 2) : (q : ℤ) ∣ u := by
  rw [pow_two] at h
  rcases pd hq h with h1 | h1 <;> exact h1

theorem desc (q : ℕ) (hq : q.Prime) (D : ℤ) (hD : ¬ (q : ℤ) ∣ D) :
    ∀ (k : ℕ) (A B : ℤ), B.natAbs = k → B ≠ 0 → (q : ℤ) * A ^ 2 = B ^ 2 * D → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A B hk hB h
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have h1 : (q : ℤ) ∣ B ^ 2 * D := ⟨A ^ 2, h.symm⟩
  have hB0 : (q : ℤ) ∣ B := by
    rcases pd hq h1 with h2 | h2
    · exact pd2 hq h2
    · exact absurd h2 hD
  obtain ⟨B', rfl⟩ := hB0
  have h2 : A ^ 2 = q * (B' ^ 2 * D) := by
    apply Int.eq_of_mul_eq_mul_left hq0
    rw [h]; grind
  obtain ⟨A', rfl⟩ := pd2 hq ⟨_, h2⟩
  have h3 : (q : ℤ) * A' ^ 2 = B' ^ 2 * D := by
    apply Int.eq_of_mul_eq_mul_left hq0
    apply Int.eq_of_mul_eq_mul_left hq0
    have e : (q : ℤ) * (q : ℤ) * ((q : ℤ) * A' ^ 2) = (q : ℤ) * ((q : ℤ) * A') ^ 2 := by grind
    grind
  have hB' : B' ≠ 0 := by rintro rfl; exact hB (by simp)
  have hlt : B'.natAbs < k := by
    rw [← hk, Int.natAbs_mul, Int.natAbs_natCast]
    have h4 := Int.natAbs_pos.2 hB'
    calc B'.natAbs < 2 * B'.natAbs := by omega
      _ ≤ q * B'.natAbs := Nat.mul_le_mul_right _ hq.two_le
  exact ih _ hlt A' B' rfl hB' h3

theorem md (y : ℚ) : y * (((y.den : ℤ)) : ℚ) = (y.num : ℚ) := by
  have h := Rat.num_divInt_den y
  rw [Rat.divInt_eq_div] at h
  have hd : (((y.den : ℤ)) : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  calc y * (((y.den : ℤ)) : ℚ) = (y.num : ℚ) / (((y.den : ℤ)) : ℚ) * (((y.den : ℤ)) : ℚ) := by rw [h]
    _ = (y.num : ℚ) := Rat.div_mul_cancel hd

theorem key (q : ℕ) (hq : q.Prime) (a : ℤ) (hns : ¬ ∃ t : ZMod q, t ^ 2 = (a : ZMod q))
    (j : ℕ) : ¬ ∃ x y : ℚ, y ^ 2 = q * x ^ (2 * j) + a := by
  rintro ⟨x, y, h⟩
  have hs : ((y.den : ℤ)) ≠ 0 := by exact_mod_cast y.den_nz
  have hn : ((x.den : ℤ)) ≠ 0 := by exact_mod_cast x.den_nz
  have hy := md y
  have hx := md x
  have hE : (q : ℤ) * ((y.den : ℤ) * x.num ^ j) ^ 2
      = ((x.den : ℤ) ^ j) ^ 2 * (y.num ^ 2 - a * (y.den : ℤ) ^ 2) := by
    have hQ : (q : ℚ) * ((((y.den : ℤ)) : ℚ) * ((x.num : ℤ) : ℚ) ^ j) ^ 2
        = ((((x.den : ℤ)) : ℚ) ^ j) ^ 2 * (((y.num : ℤ) : ℚ) ^ 2 - (a : ℚ) * (((y.den : ℤ)) : ℚ) ^ 2) := by
      rw [← hy, ← hx, mul_pow]
      have h' : x ^ (2 * j) = (x ^ j) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
      rw [h'] at h
      have e : (y * (((y.den : ℤ)) : ℚ)) ^ 2 = (q * (x ^ j) ^ 2 + a) * (((y.den : ℤ)) : ℚ) ^ 2 := by
        rw [mul_pow, h]
      rw [e, mul_pow x]
      grind
    exact_mod_cast hQ
  have hD : ¬ (q : ℤ) ∣ (y.num ^ 2 - a * (y.den : ℤ) ^ 2) := by
    intro hz
    by_cases hs0 : (q : ℤ) ∣ (y.den : ℤ)
    · have hr2 : (q : ℤ) ∣ y.num ^ 2 := by
        have := dvd_add hz (Dvd.dvd.mul_left (dvd_pow hs0 two_ne_zero) a)
        simpa using this
      have h1' : q ∣ y.num.natAbs := Int.natCast_dvd.1 (pd2 hq hr2)
      have h2' : q ∣ y.den := by simpa using Int.natCast_dvd.1 hs0
      have h3 := Nat.dvd_gcd h1' h2'
      rw [y.reduced.gcd_eq_one] at h3
      exact hq.one_lt.ne' (Nat.dvd_one.1 h3)
    · have hnd : ¬ q ∣ y.den := fun hh => hs0 (Int.natCast_dvd_natCast.2 hh)
      have cop : (y.den).Coprime q := ((hq.coprime_iff_not_dvd).2 hnd).symm
      have hinv := ZMod.coe_mul_inv_eq_one (n := q) y.den cop
      have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hz
      push_cast at hz'
      apply hns
      refine ⟨(y.num : ZMod q) * ((y.den : ZMod q))⁻¹, ?_⟩
      grind
  exact desc q hq _ hD _ _ _ rfl (pow_ne_zero _ hn) hE

theorem X_main :
    ∀ (q : ℕ) (a : ℤ), q.Prime → (¬ ∃ t : ZMod q, t ^ 2 = (a : ZMod q)) →
      (¬ ∃ x y : ℚ, y ^ 2 = q * x ^ 2 + a) ∧ (¬ ∃ x y : ℚ, y ^ 2 = q * x ^ 4 + a) := by
  intro q a hq hns
  exact ⟨fun ⟨x, y, h⟩ => key q hq a hns 1 ⟨x, y, by simpa using h⟩,
    fun ⟨x, y, h⟩ => key q hq a hns 2 ⟨x, y, by simpa using h⟩⟩

end OMA.X_mo_84152

theorem OMA.solution : type_of% @OMA.S_mo_84152.main := OMA.X_mo_84152.X_main
