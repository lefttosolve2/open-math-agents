import OMAReductions.R_oeis_a309027_R1_H2_R1

-- Step oeis-a309027.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a309027.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ X Y : ℤ, Y^2 = X^3 - 72 → Even Y

theorem OMA.aux_prime_three_mod_four (n : ℕ) :
    n % 4 = 3 → ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 4 = 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  have hn1 : n ≠ 1 := by omega
  have hp : n.minFac.Prime := Nat.minFac_prime hn1
  obtain ⟨c, hc⟩ := Nat.minFac_dvd n
  have hmod : n % 4 = (n.minFac % 4) * (c % 4) % 4 := by
    conv_lhs => rw [hc]
    rw [Nat.mul_mod]
  have hp2 : 2 ≤ n.minFac := hp.two_le
  by_cases h3 : n.minFac % 4 = 3
  · exact ⟨n.minFac, hp, ⟨c, hc⟩, h3⟩
  · have hc3 : c % 4 = 3 := by
      rcases (by omega : n.minFac % 4 = 0 ∨ n.minFac % 4 = 1 ∨ n.minFac % 4 = 2 ∨
          n.minFac % 4 = 3) with h | h | h | h <;>
      rcases (by omega : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3) with h' | h' | h' | h' <;>
      (rw [h, h'] at hmod; omega)
    have hcpos : 1 ≤ c := by omega
    have hlt : c < n := by
      have : c < n.minFac * c := by nlinarith
      omega
    obtain ⟨q, hq, hqc, hq3⟩ := ih c hlt hc3
    exact ⟨q, hq, hqc.trans (Dvd.intro_left _ hc.symm), hq3⟩

theorem OMA.solution : OMA.R_oeis_a309027_R1_H2_R1.H1 := by
  intro X Y h
  by_contra hY
  rw [Int.not_even_iff_odd] at hY
  obtain ⟨k, rfl⟩ := hY
  obtain ⟨j, rfl⟩ : Odd X := by
    rcases Int.even_or_odd X with ⟨j, rfl⟩ | hX
    · exfalso
      have e : 4 * (k ^ 2 + k) + 1 = 8 * j ^ 3 - 72 := by linear_combination h
      generalize k ^ 2 + k = A at e
      generalize j ^ 3 = B at e
      omega
    · exact hX
  -- m = X^2 + 2X + 4 = 4 (j+1)^2 + 3
  set m : ℤ := (2 * j + 1) ^ 2 + 2 * (2 * j + 1) + 4 with hm
  have hm' : m = 4 * (j + 1) ^ 2 + 3 := by rw [hm]; ring
  have hmpos : 0 < m := by rw [hm']; positivity
  have hkey : (2 * k + 1) ^ 2 + 64 = ((2 * j + 1) - 2) * m := by
    rw [hm]; linear_combination h
  have hn : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hmpos.le
  have hn4 : m.toNat % 4 = 3 := by
    have : (m.toNat : ℤ) % 4 = 3 := by
      rw [hn, hm']
      generalize (j + 1) ^ 2 = A
      omega
    omega
  obtain ⟨q, hq, hqd, hq3⟩ := OMA.aux_prime_three_mod_four _ hn4
  have : Fact q.Prime := ⟨hq⟩
  have hqm : (q : ℤ) ∣ m := by
    rw [← hn]; exact_mod_cast hqd
  have hqY : (q : ℤ) ∣ (2 * k + 1) ^ 2 + 64 := by
    rw [hkey]; exact Dvd.dvd.mul_left hqm _
  have hz : (((2 * k + 1) ^ 2 + 64 : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hqY
  push_cast at hz
  have hsq : ((2 * (k : ZMod q) + 1)) ^ 2 = -(8 : ZMod q) ^ 2 := by
    linear_combination hz
  have h8 : (8 : ZMod q) ≠ 0 := by
    intro h0
    have : ((8 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have hle : q ≤ 8 := Nat.le_of_dvd (by norm_num) this
    interval_cases q <;> simp_all
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' h8 hsq hq3
