import OMAReductions.R_oeis_a174341_R1

-- Step oeis-a174341.R1.H1: hypothesis H1 of reduction oeis-a174341.R1
-- Credit: @xor2k

namespace OMA.Proof_oeis_a174341_R1_H1

open OMA.S_oeis_a174341

private lemma num_eq_of_div_coprime (x : ℤ) (d : ℕ) (hd : d ≠ 0)
    (hcop : Nat.Coprime x.natAbs d) :
    ((x : ℚ) / (d : ℚ)).num = x := by
  let q : ℚ := ⟨x, d, hd, hcop⟩
  have hq : (q : ℚ) = (x : ℚ) / (d : ℚ) := (Rat.num_div_den q).symm
  rw [← hq]

private lemma num_div_eq_of_coprime_factor (x : ℤ) (a b c : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hxb : Nat.Coprime x.natAbs b) (hxc : Nat.Coprime x.natAbs c) :
    ((x : ℚ) / ((a * b : ℕ) : ℚ)).num = ((x : ℚ) / ((a * c : ℕ) : ℚ)).num := by
  set k : ℕ := Nat.gcd x.natAbs a
  have hk : k ≠ 0 := Nat.gcd_ne_zero_right ha
  have hkx : (k : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.gcd_dvd_left x.natAbs a)
  obtain ⟨x', hx'⟩ := hkx
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_right x.natAbs a
  have ha'_nz : a' ≠ 0 := by
    intro h; rw [h, mul_zero] at ha'; exact ha ha'
  have hx'a' : Nat.Coprime x'.natAbs a' := by
    have h := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hk)
    have h1 : x.natAbs / k = x'.natAbs := by
      have : x.natAbs = k * x'.natAbs := by rw [hx', Int.natAbs_mul, Int.natAbs_natCast]
      rw [this, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk)]
    have h2 : a / k = a' := by rw [ha', Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk)]
    rwa [h1, h2] at h
  have hx'b : Nat.Coprime x'.natAbs b := by
    have hd : x'.natAbs ∣ x.natAbs := ⟨k, by rw [hx', Int.natAbs_mul, Int.natAbs_natCast, mul_comm]⟩
    exact hxb.coprime_dvd_left hd
  have hx'c : Nat.Coprime x'.natAbs c := by
    have hd : x'.natAbs ∣ x.natAbs := ⟨k, by rw [hx', Int.natAbs_mul, Int.natAbs_natCast, mul_comm]⟩
    exact hxc.coprime_dvd_left hd
  have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have h1 : (x : ℚ) / ((a * b : ℕ) : ℚ) = (x' : ℚ) / ((a' * b : ℕ) : ℚ) := by
    have hxQ : (x : ℚ) = (k : ℚ) * (x' : ℚ) := by exact_mod_cast hx'
    have haQ : (a : ℚ) = (k : ℚ) * (a' : ℚ) := by exact_mod_cast ha'
    push_cast
    rw [hxQ, haQ]
    field_simp
  have h2 : (x : ℚ) / ((a * c : ℕ) : ℚ) = (x' : ℚ) / ((a' * c : ℕ) : ℚ) := by
    have hxQ : (x : ℚ) = (k : ℚ) * (x' : ℚ) := by exact_mod_cast hx'
    have haQ : (a : ℚ) = (k : ℚ) * (a' : ℚ) := by exact_mod_cast ha'
    push_cast
    rw [hxQ, haQ]
    field_simp
  rw [h1, h2,
    num_eq_of_div_coprime x' (a' * b) (mul_ne_zero ha'_nz hb) (hx'a'.mul_right hx'b),
    num_eq_of_div_coprime x' (a' * c) (mul_ne_zero ha'_nz hc) (hx'a'.mul_right hx'c)]

private lemma num_eq_general (r : ℚ) (m : ℕ) (hm : m ≠ 0) :
    ((r.num : ℚ) / (m : ℚ) + (r.den : ℚ) / (m : ℚ) ^ 2).num =
      (r + 1 / (m : ℚ)).num := by
  set N : ℤ := r.num
  set D : ℕ := r.den
  have hD : D ≠ 0 := r.den_nz
  have hND : Nat.Coprime N.natAbs D := r.reduced
  set g : ℕ := Nat.gcd m D
  have hg : g ≠ 0 := Nat.gcd_ne_zero_left hm
  obtain ⟨m', hm'⟩ := Nat.gcd_dvd_left m D
  obtain ⟨D', hD'⟩ := Nat.gcd_dvd_right m D
  have hm'_nz : m' ≠ 0 := by
    intro h; rw [h, mul_zero] at hm'; exact hm hm'
  have hD'_nz : D' ≠ 0 := by
    intro h; rw [h, mul_zero] at hD'; exact hD hD'
  have hm'D' : Nat.Coprime m' D' := by
    have h := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hg)
    have h1 : m / g = m' := by rw [hm', Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg)]
    have h2 : D / g = D' := by rw [hD', Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg)]
    rwa [h1, h2] at h
  have hND' : Nat.Coprime N.natAbs D' := hND.coprime_dvd_right ⟨g, by rw [hD', mul_comm]⟩
  set x : ℤ := N * (m' : ℤ) + (D' : ℤ)
  have hxm' : Nat.Coprime x.natAbs m' := by
    refine Nat.coprime_of_dvd fun p hp hpx hpm => ?_
    have hpxZ : (p : ℤ) ∣ x := Int.natCast_dvd.mpr hpx
    have hpmZ : (p : ℤ) ∣ (m' : ℤ) := Int.natCast_dvd_natCast.mpr hpm
    have hpD'Z : (p : ℤ) ∣ (D' : ℤ) := by
      have : (D' : ℤ) = x - N * (m' : ℤ) := by dsimp [x]; ring
      rw [this]
      exact dvd_sub hpxZ (dvd_mul_of_dvd_right hpmZ N)
    exact hp.not_dvd_one (hm'D'.gcd_eq_one ▸ Nat.dvd_gcd hpm (Int.natCast_dvd_natCast.mp hpD'Z))
  have hxD' : Nat.Coprime x.natAbs D' := by
    refine Nat.coprime_of_dvd fun p hp hpx hpD => ?_
    have hpxZ : (p : ℤ) ∣ x := Int.natCast_dvd.mpr hpx
    have hpDZ : (p : ℤ) ∣ (D' : ℤ) := Int.natCast_dvd_natCast.mpr hpD
    have hpNmZ : (p : ℤ) ∣ N * (m' : ℤ) := by
      have : N * (m' : ℤ) = x - (D' : ℤ) := by dsimp [x]; ring
      rw [this]
      exact dvd_sub hpxZ hpDZ
    have hpNm : p ∣ N.natAbs * m' := by
      have h := Int.natCast_dvd.mp hpNmZ
      simpa [Int.natAbs_mul] using h
    rcases hp.dvd_mul.mp hpNm with hpN | hpm
    · exact hp.not_dvd_one (hND'.gcd_eq_one ▸ Nat.dvd_gcd hpN hpD)
    · exact hp.not_dvd_one (hm'D'.gcd_eq_one ▸ Nat.dvd_gcd hpm hpD)
  have hq_eq : (N : ℚ) / (m : ℚ) + (D : ℚ) / (m : ℚ) ^ 2 =
      (x : ℚ) / ((g * (m' ^ 2) : ℕ) : ℚ) := by
    have hmQ : (m : ℚ) = (g : ℚ) * (m' : ℚ) := by exact_mod_cast hm'
    have hDQ : (D : ℚ) = (g : ℚ) * (D' : ℚ) := by exact_mod_cast hD'
    have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg
    have hm'Q : (m' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm'_nz
    dsimp [x]
    push_cast
    rw [hmQ, hDQ]
    field_simp
  have ha_eq : r + 1 / (m : ℚ) = (x : ℚ) / ((g * (D' * m') : ℕ) : ℚ) := by
    rw [← Rat.num_div_den r]
    have hmQ : (m : ℚ) = (g : ℚ) * (m' : ℚ) := by exact_mod_cast hm'
    have hDQ : (D : ℚ) = (g : ℚ) * (D' : ℚ) := by exact_mod_cast hD'
    have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg
    have hm'Q : (m' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm'_nz
    have hD'Q : (D' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD'_nz
    change (N : ℚ) / (D : ℚ) + 1 / (m : ℚ) = _
    dsimp [x]
    push_cast
    rw [hmQ, hDQ]
    field_simp
  rw [hq_eq, ha_eq]
  exact num_div_eq_of_coprime_factor x g (m' ^ 2) (D' * m')
    hg (pow_ne_zero 2 hm'_nz) (mul_ne_zero hD'_nz hm'_nz)
    (hxm'.pow_right 2) (hxD'.mul_right hxm')

end OMA.Proof_oeis_a174341_R1_H1

theorem OMA.solution : OMA.R_oeis_a174341_R1.H1 := by
  intro n
  unfold OMA.S_oeis_a174341.q OMA.S_oeis_a174341.a
  have h := OMA.Proof_oeis_a174341_R1_H1.num_eq_general (bernoulli' n) (n + 1) (Nat.succ_ne_zero n)
  simpa [Nat.cast_add, Nat.cast_one] using h
