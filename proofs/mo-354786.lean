import OMAStatements.S_mo_354786

open OMA.S_mo_354786

private theorem prime_factor_three (n : ℕ) (hn : n % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : n.Prime
    · exact ⟨n, hp, hn, dvd_refl n⟩
    obtain ⟨p, hp', hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    by_cases hp3 : p % 4 = 3
    · exact ⟨p, hp', hp3, hpn⟩
    obtain ⟨q, rfl⟩ := hpn
    have hn' : (p % 4 * (q % 4)) % 4 = 3 := by rwa [← Nat.mul_mod]
    have hq3 : q % 4 = 3 := by
      have hpLt := Nat.mod_lt p (by decide : 0 < 4)
      have hqLt := Nat.mod_lt q (by decide : 0 < 4)
      interval_cases p % 4 <;> interval_cases q % 4 <;> simp_all
    have hq : q < p * q := by
      have := hp'.two_le
      nlinarith [show 0 < q by omega]
    obtain ⟨r, hr, hr3, hrq⟩ := ih q hq hq3
    exact ⟨r, hr, hr3, dvd_mul_of_dvd_right hrq p⟩

theorem OMA.solution : type_of% @OMA.S_mo_354786.main := by
  intro s hs
  dsimp
  let m := 4 * ∏ p ∈ s, p
  have hm4 : 4 ∣ m := dvd_mul_right _ _
  have hpm (p : ℕ) (hp : p ∈ s) : p ∣ m :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun k : ℕ => k) hp) _
  have hm : 0 < m := mul_pos (by decide) (Finset.prod_pos fun p hp => (hs p hp).pos)
  have hmInt (p : ℕ) (hp : p ∣ m) : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hp
  have hmod (x k : ℤ) : (x + (m : ℤ) * k) % 4 = x % 4 :=
    calc
      (x + (m : ℤ) * k) % 4 = (x % 4 + ((m : ℤ) * k) % 4) % 4 := Int.add_emod ..
      _ = x % 4 := by
        have hz : ((m : ℤ) * k) % 4 = 0 := Int.emod_eq_zero_of_dvd
          (dvd_mul_of_dvd_left (hmInt 4 hm4) k)
        rw [hz, add_zero, Int.emod_emod]
  have hpres (x k : ℤ) (p : ℕ) (hp : p ∈ s) :
      ¬ (p : ℤ) ∣ x → ¬ (p : ℤ) ∣ x + (m : ℤ) * k := by
    intro hx h
    have hh := Int.dvd_sub h (dvd_mul_of_dvd_left (hmInt p (hpm p hp)) k)
    exact hx (by simpa using hh)
  constructor
  · intro x hx
    exact ⟨m, hm, fun k => ⟨(hmod x k).trans hx.1, fun p hp => hpres x k p hp (hx.2 p hp)⟩⟩
  · let n := m - 1
    have hn : (n : ℤ) = -1 + (m : ℤ) * 1 := by omega
    have hn3 : (n : ℤ) % 4 = 3 := by rw [hn, hmod]; decide
    have hn3' : n % 4 = 3 := by exact_mod_cast hn3
    have hnAvoid (p : ℕ) (hp : p ∈ s) : ¬ (p : ℤ) ∣ (n : ℤ) := by
      rw [hn]
      apply hpres (-1) 1 p hp
      intro hd
      have hd' : (p : ℤ) ∣ 1 := by simpa using dvd_neg.mpr hd
      have : p ∣ 1 := by exact_mod_cast hd'
      have hpTwo := (hs p hp).two_le
      have hpOne := Nat.dvd_one.mp this
      omega
    obtain ⟨p, hp, hp3, hpn⟩ := prime_factor_three n hn3'
    exact ⟨n, p, ⟨hn3, hnAvoid⟩, hp, hp3, hpn,
      fun h => hnAvoid p h (by exact_mod_cast hpn)⟩
