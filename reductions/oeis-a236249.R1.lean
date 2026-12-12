import OMAStatements.S_oeis_a236249

-- Reduction of Zhi-Wei Sun's central-binomial prime conjecture.
-- Statement credit: @gblacher2.

namespace OMA.R_oeis_a236249_R1

open OMA.S_oeis_a236249 (S prime)

private theorem nth_prime_le_double (n : ℕ) :
    Nat.nth Nat.Prime (n + 1) ≤ 2 * Nat.nth Nat.Prime n := by
  have hp := Nat.prime_nth_prime n
  obtain ⟨r, hr, hpr, hrb⟩ := Nat.exists_prime_lt_and_le_two_mul _ hp.ne_zero
  by_contra! h
  exact (not_le_of_gt hpr) (Nat.le_nth_of_lt_nth_succ (hrb.trans_lt h) hr)

private theorem nth_prime_upper (n : ℕ) : Nat.nth Nat.Prime n ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ n ih =>
    simpa only [pow_succ, mul_comm] using
      (nth_prime_le_double n).trans (Nat.mul_le_mul_left 2 ih)

private theorem twice_lt_prime {m : ℕ} (hm : 5 ≤ m) : 2 * m < prime m := by
  have h (n : ℕ) : 2 * (n + 5) < Nat.nth Nat.Prime (n + 4) := by
    induction n with
    | zero => norm_num [Nat.nth_prime_four_eq_eleven]
    | succ n ih =>
      have hlt : Nat.nth Nat.Prime (n + 4) < Nat.nth Nat.Prime (n + 1 + 4) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
      have ha := (Nat.prime_nth_prime (n + 4)).eq_two_or_odd.resolve_left (by omega)
      have hb := (Nat.prime_nth_prime (n + 1 + 4)).eq_two_or_odd.resolve_left (by omega)
      change 2 * (n + 1 + 5) < Nat.nth Nat.Prime (n + 1 + 4)
      omega
  unfold prime
  simpa only [show m - 5 + 5 = m by omega, show m - 5 + 4 = m - 1 by omega] using h (m - 5)

private theorem central_double (m : ℕ) : 2 * m.centralBinom ≤ (m + 1).centralBinom := by
  apply Nat.le_of_mul_le_mul_left (c := m + 1) ?_ (by omega)
  rw [Nat.succ_mul_centralBinom_succ]
  calc
    (m + 1) * (2 * m.centralBinom) = (2 * (m + 1)) * m.centralBinom := by ring
    _ ≤ (2 * (2 * m + 1)) * m.centralBinom := Nat.mul_le_mul_right _ (by omega)

private theorem central_lower {m : ℕ} (hm : 3 ≤ m) : 2 ^ (m + 1) ≤ m.centralBinom := by
  have h (n : ℕ) : 2 ^ (n + 3 + 1) ≤ (n + 3).centralBinom := by
    induction n with
    | zero => decide
    | succ n ih =>
      have hd := (Nat.mul_le_mul_left 2 ih).trans (central_double (n + 3))
      rw [show n + 1 + 3 + 1 = (n + 3 + 1) + 1 by omega, pow_succ, mul_comm]
      simpa only [Nat.succ_eq_add_one, add_right_comm n 1 3] using hd
  simpa only [show m - 3 + 3 = m by omega] using h (m - 3)

/-- The central binomial difference grows beyond its index. -/
theorem index_lt_difference {m : ℕ} (hm : 5 ≤ m) :
    m < m.centralBinom - prime m := by
  have hp : prime m ≤ 2 ^ m := by
    have hn := nth_prime_upper (m - 1)
    rwa [show m - 1 + 1 = m by omega] at hn
  have hc := central_lower (m := m) (by omega)
  rw [pow_succ] at hc
  have hg : m < 2 ^ m := Nat.lt_two_pow_self
  omega

private theorem prime_prime (m : ℕ) : (prime m).Prime := Nat.prime_nth_prime (m - 1)

private theorem smaller_binomial_divisor_not_dvd_difference {m r : ℕ} (hm : 5 ≤ m)
    (hr : r.Prime) (hlt : r < prime m) (hc : r ∣ m.centralBinom) :
    ¬r ∣ m.centralBinom - prime m := by
  intro h
  have hle : prime m ≤ m.centralBinom := by
    have := index_lt_difference hm
    omega
  have hp : r ∣ prime m := by
    have hs := Nat.dvd_sub hc h
    rwa [Nat.sub_sub_self hle] at hs
  rcases (prime_prime m).eq_one_or_self_of_dvd r hp with h1 | hp'
  · exact hr.ne_one h1
  · omega

/-- Every prime in `(m, 2*m]` divides the binomial coefficient and misses the difference. -/
theorem middle_prime_not_dvd {m r : ℕ} (hm : 5 ≤ m) (hr : r.Prime)
    (hmr : m < r) (hr2m : r ≤ 2 * m) : ¬r ∣ m.centralBinom - prime m := by
  apply smaller_binomial_divisor_not_dvd_difference hm hr (hr2m.trans_lt (twice_lt_prime hm))
  simpa [Nat.centralBinom_eq_two_mul_choose, two_mul] using
    hr.dvd_choose_add hmr hmr (by omega)

/-- Every fixed finite prime sieve has arbitrarily large surviving indices. The moving
cutoff in `H1` therefore asks for more than any fixed family of prime tests. -/
theorem fixed_sieve_survives (R B : ℕ) :
    ∃ m > B, 5 ≤ m ∧ ∀ r : ℕ, r.Prime → r ≤ R → ¬r ∣ m.centralBinom - prime m := by
  let t := B + R + 6
  let m := R.factorial * t - 1
  have hfac := Nat.factorial_pos R
  have ht : B + R + 6 ≤ R.factorial * t := by
    simpa only [one_mul] using Nat.mul_le_mul_right t (show 1 ≤ R.factorial by omega)
  have hm1 : m + 1 = R.factorial * t := by dsimp [m]; omega
  have hmb : B + R + 5 ≤ m := by dsimp [m]; omega
  have hm5 : 5 ≤ m := by omega
  refine ⟨m, by omega, hm5, ?_⟩
  intro r hr hrR
  have hd : r ∣ m + 1 := (Nat.dvd_factorial hr.pos hrR).trans ⟨t, hm1⟩
  have hlt := twice_lt_prime hm5
  exact smaller_binomial_divisor_not_dvd_difference hm5 hr (by omega)
    (hd.trans (Nat.succ_dvd_centralBinom m))

/-- In base three a digit `2` forces a zero residue. Otherwise each digit `1` contributes
one factor of two to the residue of the central binomial coefficient. -/
theorem central_mod_three (m : ℕ) : m.centralBinom % 3 =
    if 2 ∈ Nat.digits 3 m then 0 else 2 ^ (Nat.digits 3 m).count 1 % 3 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m; simp
    have ih' := ih (m / 3) (Nat.div_lt_self (by omega) (by decide))
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * m) (k := m) (p := 3)
    change ((2 * m).choose m) % 3 =
      (((2 * m) % 3).choose (m % 3) * ((2 * m) / 3).choose (m / 3)) % 3 at hl
    rw [← Nat.centralBinom_eq_two_mul_choose] at hl
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hm, hl]
    rcases (show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega) with h0 | h1 | h2
    · have hrem : (2 * m) % 3 = 0 := by omega
      have hquo : (2 * m) / 3 = 2 * (m / 3) := by omega
      rw [hrem, h0, hquo, ← Nat.centralBinom_eq_two_mul_choose]
      simpa using ih'
    · have hrem : (2 * m) % 3 = 2 := by omega
      have hquo : (2 * m) / 3 = 2 * (m / 3) := by omega
      rw [hrem, h1, hquo, ← Nat.centralBinom_eq_two_mul_choose]
      change (2 * (m / 3).centralBinom) % 3 = _
      by_cases h : 2 ∈ Nat.digits 3 (m / 3)
      · simp only [if_pos h] at ih'
        simp [h, Nat.mul_mod 2 (m / 3).centralBinom 3, ih']
      · simp only [if_neg h] at ih'
        simp [h, pow_succ, Nat.mul_comm, Nat.mul_mod 2 (m / 3).centralBinom 3, ih']
    · have hrem : (2 * m) % 3 = 1 := by omega
      rw [hrem, h2]
      simp

/-- For large indices the ternary residue test and the two separated prime-divisor tests
characterize primality of the difference. -/
theorem difference_prime_iff {m : ℕ} (hm : 5 ≤ m) :
    let d := m.centralBinom - prime m
    d.Prime ↔
      (if 2 ∈ Nat.digits 3 m then 0 else 2 ^ (Nat.digits 3 m).count 1 % 3) ≠ prime m % 3 ∧
      (∀ r : ℕ, r.Prime → 3 < r → r ≤ m → ¬r ∣ d) ∧
      (∀ r : ℕ, r.Prime → 2 * m < r → r ≤ d.sqrt → ¬r ∣ d) := by
  dsimp only
  let d := m.centralBinom - prime m
  rw [← central_mod_three m]
  have hmd : m < d := index_lt_difference hm
  have hle : prime m ≤ m.centralBinom := by dsimp [d] at hmd; omega
  have hthree : (3 ∣ d) ↔ m.centralBinom % 3 = prime m % 3 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    dsimp [d]; omega
  constructor
  · intro hp
    have hnot (r : ℕ) (hr : r.Prime) (hlt : r < d) : ¬r ∣ d := by
      intro hd
      rcases hp.eq_one_or_self_of_dvd r hd with h | h
      · exact hr.ne_one h
      · omega
    refine ⟨fun h => hnot 3 Nat.prime_three (by omega) (hthree.mpr h), ?_, ?_⟩
    · intro r hr _ hrm
      exact hnot r hr (hrm.trans_lt hmd)
    · intro r hr _ hrs
      have hs := Nat.le_sqrt.mp hrs
      have hr2 := hr.two_le
      exact hnot r hr (by nlinarith)
  · rintro ⟨h3, hlo, hhi⟩
    by_contra hn
    let r := d.minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hd : r ∣ d := Nat.minFac_dvd d
    have hrs : r ≤ d.sqrt := Nat.le_sqrt.mpr (by
      simpa only [r, pow_two] using Nat.minFac_sq_le_self (by omega : 0 < d) hn)
    by_cases hlarge : 2 * m < r
    · exact hhi r hr hlarge hrs hd
    by_cases hmiddle : m < r
    · exact middle_prime_not_dvd hm hr hmiddle (by omega) hd
    by_cases hr3 : 3 < r
    · exact hlo r hr hr3 (by omega) hd
    have hralt : r = 2 ∨ r = 3 := by have := hr.two_le; omega
    rcases hralt with hr2 | hr3'
    · have he : m.centralBinom % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp
        (Nat.two_dvd_centralBinom_of_one_le (by omega))
      have hop : prime m % 2 = 1 := (prime_prime m).eq_two_or_odd.resolve_left (by
        have := twice_lt_prime hm; omega)
      have hed : d % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (hr2 ▸ hd)
      dsimp [d] at hed
      omega
    · exact h3 (hthree.mp (hr3' ▸ hd))

private theorem target_of_cofinal
    (h : ∀ B : ℕ, ∃ m > B, 5 ≤ m ∧ (m.centralBinom - prime m).Prime) : S.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨m, hBm, hm, hp⟩ := h B
  have hd := index_lt_difference hm
  have hle : prime m ≤ m.centralBinom := by omega
  refine ⟨m.centralBinom - prime m, ⟨hp, m, by omega, ?_⟩, hBm.trans hd⟩
  rw [← Nat.centralBinom_eq_two_mul_choose, Nat.cast_sub hle]

private theorem cofinal_of_target (h : S.Infinite) (B : ℕ) :
    ∃ m > B, 5 ≤ m ∧ (m.centralBinom - prime m).Prime := by
  obtain ⟨p, ⟨hp, m, _, he⟩, hbig⟩ := h.exists_gt (4 ^ max B 4)
  rw [← Nat.centralBinom_eq_two_mul_choose] at he
  have hle : p ≤ m.centralBinom := by omega
  have hm : max B 4 < m := by
    by_contra! hs
    exact (not_le_of_gt hbig)
      (hle.trans ((Nat.centralBinom_le_four_pow m).trans (Nat.pow_le_pow_right (by decide) hs)))
  have hcp : prime m ≤ m.centralBinom := by omega
  have hep : p = m.centralBinom - prime m := by
    exact_mod_cast he.trans (Nat.cast_sub (R := ℤ) hcp).symm
  exact ⟨m, by omega, by omega, hep ▸ hp⟩

/-- Cofinal indices pass the ternary residue and all other prime tests through the index. -/
def H1 : Prop := ∀ B : ℕ, ∃ m > B, 5 ≤ m ∧
  (if 2 ∈ Nat.digits 3 m then 0 else 2 ^ (Nat.digits 3 m).count 1 % 3) ≠ prime m % 3 ∧
  ∀ r : ℕ, r.Prime → 3 < r → r ≤ m → ¬r ∣ m.centralBinom - prime m

/-- For cofinally many cutoffs, the first survivor of the lower tests has no prime factor
above twice the index and at most the square root of the difference. -/
def H2 : Prop := ∀ B : ℕ, ∃ C ≥ B, ∀ m > C, 5 ≤ m →
  (if 2 ∈ Nat.digits 3 m then 0 else 2 ^ (Nat.digits 3 m).count 1 % 3) ≠ prime m % 3 →
  (∀ r : ℕ, r.Prime → 3 < r → r ≤ m → ¬r ∣ m.centralBinom - prime m) →
  (∀ j > C, 5 ≤ j →
    (if 2 ∈ Nat.digits 3 j then 0 else 2 ^ (Nat.digits 3 j).count 1 % 3) ≠ prime j % 3 →
    (∀ r : ℕ, r.Prime → 3 < r → r ≤ j → ¬r ∣ j.centralBinom - prime j) → m ≤ j) →
  ∀ r : ℕ, r.Prime → 2 * m < r → r ≤ (m.centralBinom - prime m).sqrt →
    ¬r ∣ m.centralBinom - prime m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236249.main := by
  classical
  intro h₁ h₂
  apply target_of_cofinal
  intro B
  obtain ⟨C, hBC, hs⟩ := h₂ B
  let m := Nat.find (h₁ C)
  obtain ⟨hCm, hm, h3, hlo⟩ := Nat.find_spec (h₁ C)
  have hhi := hs m hCm hm h3 hlo
    (fun j hj hj5 hj3 hjlo => Nat.find_min' (h₁ C) ⟨hj, hj5, hj3, hjlo⟩)
  exact ⟨m, hBC.trans_lt hCm, hm, (difference_prime_iff hm).mpr ⟨h3, hlo, hhi⟩⟩

/-- The two sieve obligations are jointly equivalent to infinitude of the prime values. -/
theorem target_iff_split_sieve : (type_of% @OMA.S_oeis_a236249.main) ↔ H1 ∧ H2 := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  intro h
  constructor
  · intro B
    obtain ⟨m, hBm, hm, hp⟩ := cofinal_of_target h B
    obtain ⟨h3, hlo, _⟩ := (difference_prime_iff hm).mp hp
    exact ⟨m, hBm, hm, h3, hlo⟩
  · intro B
    obtain ⟨m, hBm, hm, hp⟩ := cofinal_of_target h B
    obtain ⟨h3, hlo, hhi⟩ := (difference_prime_iff hm).mp hp
    refine ⟨m - 1, by omega, ?_⟩
    intro j hj _ _ _ hmin
    have hjm := hmin m (by omega) hm h3 hlo
    have he : j = m := by omega
    subst j
    exact hhi

end OMA.R_oeis_a236249_R1
