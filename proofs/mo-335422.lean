import OMAStatements.S_mo_335422

namespace OMA.P_mo_335422

theorem three_mod (n : ℕ) : n % 4 = 3 → ∃ p, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  have hn1 : n ≠ 1 := by omega
  have hp : n.minFac.Prime := Nat.minFac_prime hn1
  have hpd : n.minFac ∣ n := Nat.minFac_dvd n
  by_cases h3 : n.minFac % 4 = 3
  · exact ⟨n.minFac, hp, hpd, h3⟩
  obtain ⟨q, hq⟩ := hpd
  have hp2 := hp.two_le
  rcases hp.eq_two_or_odd with h2 | hodd
  · rw [h2] at hq; omega
  have h1 : n.minFac % 4 = 1 := by omega
  have hqm : q % 4 = 3 := by
    have := Nat.mul_mod n.minFac q 4
    rw [← hq, hn, h1, one_mul, Nat.mod_mod] at this
    omega
  have hq0 : 0 < q := by omega
  have hlt : q < n := by
    rw [hq]
    calc q = 1 * q := (one_mul q).symm
      _ < n.minFac * q := Nat.mul_lt_mul_of_pos_right (by omega) hq0
  obtain ⟨r, hr, hrq, hr3⟩ := ih q hlt hqm
  exact ⟨r, hr, hq ▸ Dvd.dvd.mul_left hrq _, hr3⟩

theorem key : ∀ k : ℕ, 0 < k →
    ((∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (k : ℤ) = 4 * m * n - m - n) ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ 4 * k + 1 ∧ p % 4 = 3) := by
  intro k _
  constructor
  · rintro ⟨m, n, hm, hn, hk⟩
    obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
    have hk' : (k : ℤ) = ((4 * a * b + 3 * a + 3 * b + 2 : ℕ) : ℤ) := by
      rw [hk]; push_cast; ring
    have hk'' : k = 4 * a * b + 3 * a + 3 * b + 2 := by exact_mod_cast hk'
    obtain ⟨p, hp, hpd, hp3⟩ := three_mod (4 * a + 3) (by omega)
    refine ⟨p, hp, dvd_trans hpd ⟨4 * b + 3, ?_⟩, hp3⟩
    rw [hk'']; ring
  · rintro ⟨p, hp, ⟨q, hq⟩, hp3⟩
    have hq3 : q % 4 = 3 := by
      have := Nat.mul_mod p q 4
      rw [← hq, hp3] at this
      have : (4 * k + 1) % 4 = 1 := by omega
      omega
    obtain ⟨a, ha⟩ : ∃ a, p = 4 * a + 3 := ⟨p / 4, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, q = 4 * b + 3 := ⟨q / 4, by omega⟩
    refine ⟨a + 1, b + 1, by omega, by omega, ?_⟩
    have h : 4 * k + 1 = 16 * (a * b) + 12 * a + 12 * b + 9 := by rw [hq, ha, hb]; ring
    have h' : k = 4 * (a * b) + 3 * a + 3 * b + 2 := by omega
    rw [h']; push_cast; ring

end OMA.P_mo_335422

theorem OMA.solution : type_of% @OMA.S_mo_335422.main := OMA.P_mo_335422.key
