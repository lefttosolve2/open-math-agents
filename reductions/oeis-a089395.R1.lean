import OMAStatements.S_oeis_a089395

-- Reduction oeis-a089395.R1 of the infinitude conjecture for prime-productive numbers.
-- Credit: @luciusacarr

namespace OMA.R_oeis_a089395_R1

open OMA.S_oeis_a089395 (IsPrimeProductive)

private theorem cut_prime {m i : ℕ} (hm : IsPrimeProductive m) (hi : 1 ≤ i)
    (hpow : 10 ^ i ≤ m) : ((m / 10 ^ i) * (m % 10 ^ i) + 1).Prime :=
  hm.2 i hi ((Nat.lt_digits_length_iff (by decide) m).mpr hpow)

private theorem productive_even {m : ℕ} (hm : IsPrimeProductive m) (hm1 : 1 < m) : Even m := by
  have hodd := hm.1.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd
  exact ⟨k, by omega⟩

private theorem suffix_even {m i : ℕ} (hm : Even m) (hi : 1 ≤ i) : Even (m % 10 ^ i) := by
  have hbase : 10 ^ i ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self 10 (by omega : i ≠ 0)))
  have hsplit := (hbase.mul_right (m / 10 ^ i)).add (Nat.ModEq.refl (m % 10 ^ i))
  rw [Nat.div_add_mod, zero_mul, zero_add] at hsplit
  exact even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp
    (hsplit.symm.trans (Nat.modEq_zero_iff_dvd.mpr hm.two_dvd)))

/-- The last digit of a prime-productive number with at least three digits is nonzero and even. -/
theorem last_digit {m : ℕ} (hm : IsPrimeProductive m) (hm100 : 100 ≤ m) :
    m % 10 = 2 ∨ m % 10 = 4 ∨ m % 10 = 6 ∨ m % 10 = 8 := by
  have he := Nat.even_iff.mp (suffix_even (productive_even hm (by omega)) (i := 1) (by decide))
  have hp := cut_prime hm (i := 1) (by decide) (by norm_num; omega)
  have hz : m % 10 ≠ 0 := by
    intro h
    exact hp.ne_one (by simp [h])
  have hb := Nat.mod_lt m (by decide : 0 < 10)
  norm_num at he
  omega

private theorem split_product_ne_two {m i : ℕ} (hm : IsPrimeProductive m) (hm100 : 100 ≤ m)
    (hi : 1 ≤ i) : (m / 10 ^ i) * (m % 10 ^ i) ≠ 2 := by
  intro h
  have hd : m % 10 ^ i ∣ 2 := h ▸ Nat.dvd_mul_left _ _
  have he := Nat.even_iff.mp (suffix_even (productive_even hm (by omega)) hi)
  have hb : m % 10 ^ i = 2 := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (by omega)
  have ha : m / 10 ^ i = 1 := by rw [hb] at h; omega
  have hform : m = 10 ^ i + 2 := by
    simpa [ha, hb] using (Nat.div_add_mod m (10 ^ i)).symm
  have hi2 : 2 ≤ i := by
    by_contra! hlt
    have heq : i = 1 := by omega
    norm_num [heq] at hform
    omega
  let j := i - 1
  have hji : i = j + 1 := by dsimp [j]; omega
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hj10 : 10 ≤ 10 ^ j := Nat.pow_le_pow_right (by decide : 0 < 10) hj
  have hjpos : 0 < 10 ^ j := by omega
  have hm' : m = 10 ^ j * 10 + 2 := by rw [hform, hji, pow_succ]
  have hvalid : 10 ^ j ≤ m := by
    rw [hm']
    have hmul := Nat.le_mul_of_pos_right (10 ^ j) (by decide : 0 < 10)
    omega
  have hp := cut_prime hm hj hvalid
  rw [hm', Nat.mul_add_div hjpos, Nat.mul_add_mod, Nat.div_eq_of_lt (by omega : 2 < 10 ^ j),
    Nat.mod_eq_of_lt (by omega : 2 < 10 ^ j)] at hp
  exact (by decide : ¬Nat.Prime 21) hp

/-- If a prime-productive number with at least three digits is divisible by three,
then each decimal prefix is divisible by three. -/
theorem prefix_mod_three {m : ℕ} (hm : IsPrimeProductive m) (hm100 : 100 ≤ m)
    (hm3 : m % 3 = 0) (i : ℕ) (hi : 10 ^ i ≤ m) : (m / 10 ^ i) % 3 = 0 := by
  by_cases hi0 : i = 0
  · simpa [hi0] using hm3
  have hi1 : 1 ≤ i := by omega
  let a := m / 10 ^ i
  let b := m % 10 ^ i
  have hbase : 10 ^ i ≡ 1 [MOD 3] := by
    simpa only [one_pow] using (show 10 ≡ 1 [MOD 3] by decide).pow i
  have hsplit : m ≡ a + b [MOD 3] := by
    have h := (hbase.mul_right a).add (Nat.ModEq.refl b)
    change 10 ^ i * (m / 10 ^ i) + m % 10 ^ i ≡ 1 * a + b [MOD 3] at h
    rwa [Nat.div_add_mod, one_mul] at h
  have hsum : (a % 3 + b % 3) % 3 = 0 := by
    rw [← Nat.add_mod]
    have heq : m % 3 = (a + b) % 3 := hsplit
    exact heq.symm.trans hm3
  change a % 3 = 0
  by_contra ha
  have hdiv : 3 ∣ a * b + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    calc
      (a * b + 1) % 3 = (a % 3 * (b % 3) + 1) % 3 := by
        simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.reduceMod]
      _ = 0 := by
        have ha3 := Nat.mod_lt a (by decide : 0 < 3)
        have hb3 := Nat.mod_lt b (by decide : 0 < 3)
        generalize a % 3 = r at hsum ha ha3 ⊢
        generalize b % 3 = s at hsum hb3 ⊢
        interval_cases r <;> interval_cases s <;> omega
  have hp : (a * b + 1).Prime := cut_prime hm hi1 hi
  have hp3 := ((Nat.dvd_prime hp).mp hdiv).resolve_left (by decide)
  exact split_product_ne_two hm hm100 hi1 (show a * b = 2 by omega)

/-- In the divisible-by-three case each decimal digit is one of `0`, `3`, `6`, and `9`. -/
theorem digit_mod_three {m : ℕ} (hm : IsPrimeProductive m) (hm100 : 100 ≤ m)
    (hm3 : m % 3 = 0) (i : ℕ) (hi : 10 ^ i ≤ m) : ((m / 10 ^ i) % 10) % 3 = 0 := by
  let a := m / 10 ^ i
  have ha : a % 3 = 0 := prefix_mod_three hm hm100 hm3 i hi
  have hnext : (a / 10) % 3 = 0 := by
    dsimp [a]
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
    by_cases h : 10 ^ (i + 1) ≤ m
    · exact prefix_mod_three hm hm100 hm3 _ h
    · rw [Nat.div_eq_of_lt (by omega : m < 10 ^ (i + 1))]
  have h := ((show 10 ≡ 1 [MOD 3] by decide).mul_right (a / 10)).add (Nat.ModEq.refl (a % 10))
  rw [Nat.div_add_mod, one_mul] at h
  have heq : a % 3 = (a / 10 + a % 10) % 3 := h
  rw [Nat.add_mod, hnext, zero_add, Nat.mod_mod, ha] at heq
  exact heq.symm

private theorem short_cuts {m : ℕ} (hm : IsPrimeProductive m) :
    ∀ i : ℕ, 1 ≤ i → 10 ^ (2 * i) ≤ m → ((m / 10 ^ i) * (m % 10 ^ i) + 1).Prime := by
  intro i hi hb
  exact cut_prime hm hi ((Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : i ≤ 2 * i)).trans hb)

/-- The digit restrictions and the primality tests at the shorter-suffix cuts have unbounded solutions. -/
def H1 : Prop := ∀ B : ℕ, ∃ m : ℕ, B < m ∧ 100 ≤ m ∧
  (m % 10 = 2 ∨ m % 10 = 4 ∨ m % 10 = 6 ∨ m % 10 = 8) ∧
  (m % 3 = 0 → ∀ i : ℕ, 10 ^ i ≤ m → ((m / 10 ^ i) % 10) % 3 = 0) ∧
  (m + 1).Prime ∧
  ∀ i : ℕ, 1 ≤ i → 10 ^ (2 * i) ≤ m → ((m / 10 ^ i) * (m % 10 ^ i) + 1).Prime

/-- Beyond cofinally many cutoffs, the first shorter-cut candidate also passes all longer cuts. -/
def H2 : Prop :=
  let short := fun m : ℕ => 100 ≤ m ∧
    (m % 10 = 2 ∨ m % 10 = 4 ∨ m % 10 = 6 ∨ m % 10 = 8) ∧
    (m % 3 = 0 → ∀ i : ℕ, 10 ^ i ≤ m → ((m / 10 ^ i) % 10) % 3 = 0) ∧
    (m + 1).Prime ∧
    ∀ i : ℕ, 1 ≤ i → 10 ^ (2 * i) ≤ m → ((m / 10 ^ i) * (m % 10 ^ i) + 1).Prime
  ∀ B : ℕ, ∃ C : ℕ, B ≤ C ∧ ∀ m : ℕ, C < m → short m →
    (∀ r : ℕ, C < r → short r → m ≤ r) →
    ∀ i : ℕ, 1 ≤ i → 10 ^ i ≤ m → m < 10 ^ (2 * i) →
      ((m / 10 ^ i) * (m % 10 ^ i) + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a089395.main := by
  classical
  intro h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨C, hBC, hlong⟩ := h₂ B
  let m := Nat.find (h₁ C)
  have ⟨hCm, hshort⟩ := Nat.find_spec (h₁ C)
  have hl := hlong m hCm hshort (fun r hr hs => Nat.find_min' (h₁ C) ⟨hr, hs⟩)
  obtain ⟨_, _, _, hp, hs⟩ := hshort
  refine ⟨m, ⟨hp, ?_⟩, by omega⟩
  intro i hi hlen
  have hpow := (Nat.lt_digits_length_iff (by decide) m).mp hlen
  by_cases hb : 10 ^ (2 * i) ≤ m
  · exact hs i hi hb
  · exact hl i hi hpow (by omega)

/-- The shorter-cut candidate condition and the longer-cut lift together characterize infinitude. -/
theorem target_iff_cut_ranges : (type_of% @OMA.S_oeis_a089395.main) ↔ H1 ∧ H2 := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  intro h
  constructor
  · intro B
    obtain ⟨m, hm, hBm⟩ := h.exists_gt (max B 99)
    have hm100 : 100 ≤ m := by omega
    exact ⟨m, by omega, hm100, last_digit hm hm100, digit_mod_three hm hm100,
      hm.1, short_cuts hm⟩
  · intro B
    obtain ⟨p, hp, hBp⟩ := h.exists_gt (max B 99)
    have hp100 : 100 ≤ p := by omega
    refine ⟨p - 1, by omega, ?_⟩
    intro m hm _ hmin i hi hpow _
    have hmp := hmin p (by omega) ⟨hp100, last_digit hp hp100, digit_mod_three hp hp100,
      hp.1, short_cuts hp⟩
    have heq : m = p := by omega
    subst m
    exact cut_prime hp hi hpow

end OMA.R_oeis_a089395_R1
