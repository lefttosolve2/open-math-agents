import OMAStatements.S_oeis_a399051

namespace OMA.R_oeis_a399051_R1

open OMA.S_oeis_a399051

private theorem two_dvd_primorial {m : ℕ} (hm : 2 ≤ m) : 2 ∣ primorial m :=
  Nat.prime_two.dvd_primorial_iff.mpr hm

private theorem odd_half_primorial {m : ℕ} (hm : 2 ≤ m) : Odd (primorial m / 2) := by
  apply Nat.not_even_iff_odd.mp
  rintro ⟨k, hk⟩
  have he := Nat.div_mul_cancel (two_dvd_primorial hm)
  have hd : 2 * 2 ∣ primorial m := ⟨k, by omega⟩
  have hu := squarefree_primorial m 2 hd
  exact (by decide : ¬ IsUnit (2 : ℕ)) hu

private theorem prime_factor_outside {m : ℕ} (hm : 5 ≤ m) :
    ∃ q : ℕ, q.Prime ∧ m < q ∧ q ≤ primorial m / 2 - 2 := by
  let M := primorial m / 2
  have hM : 15 ≤ M := by
    have h := Nat.div_le_div_right (c := 2) (primorial_mono hm)
    rw [show primorial 5 = 30 by decide] at h
    exact h
  have hM_odd : Odd M := odd_half_primorial (by omega)
  let q := (M - 2).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ M - 2 := Nat.minFac_dvd _
  have hq2 : q ≠ 2 := by
    intro he
    have ho : Odd (M - 2) := (Nat.odd_sub (by omega)).mpr (by simpa using hM_odd)
    exact ho.not_two_dvd_nat (he ▸ hqd)
  refine ⟨q, hq, ?_, Nat.minFac_le (by omega)⟩
  by_contra! hle
  have hd : q ∣ M * 2 := by
    rw [Nat.div_mul_cancel (two_dvd_primorial (by omega : 2 ≤ m))]
    exact hq.dvd_primorial_iff.mpr hle
  have hn : ¬ q ∣ 2 := fun h => ((Nat.dvd_prime Nat.prime_two).mp h).elim hq.ne_one hq2
  have hqM : q ∣ M := (hq.dvd_mul.mp hd).resolve_right hn
  have hdiff := Nat.dvd_sub hqM hqd
  rw [show M - (M - 2) = 2 by omega] at hdiff
  exact hn hdiff

private theorem half_primorial_step {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    primorial p / 2 = p * (primorial (p - 1) / 2) := by
  have hstep : p - 1 + 1 = p := by omega
  have hs := Nat.primesLE_succ (p - 1)
  rw [hstep, if_pos hp] at hs
  have hn : p ∉ (p - 1).primesLE := fun h => by
    have := Nat.le_of_mem_primesLE h
    omega
  rw [primorial_eq_prod_primesLE, hs, Finset.prod_insert hn, ← primorial_eq_prod_primesLE]
  exact Nat.mul_div_assoc _ (two_dvd_primorial (by omega))

/-- At a prime `p ≥ 7`, the entire interval of width `p²` preceding the odd primorial
lies above `p`. Use a prime divisor of the preceding odd primorial minus two. -/
theorem prime_lt_short_interval {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    p < primorial p / 2 - p ^ 2 := by
  obtain ⟨q, _, hq, hle⟩ := prime_factor_outside (m := p - 1) (by omega)
  have hprev : p + 2 ≤ primorial (p - 1) / 2 := by omega
  have hm := Nat.mul_le_mul_left p hprev
  rw [half_primorial_step hp hp7]
  rw [mul_add, ← pow_two] at hm
  omega

private theorem offset_of_prime {n q : ℕ} (hn : 3 ≤ n) (hq : q.Prime)
    (hpq : prime n < q) (hqM : q < primorial (prime n) / 2) :
    0 < primorial (prime n) / 2 - q ∧ Even (primorial (prime n) / 2 - q) ∧
    (primorial (prime n) / 2 - (primorial (prime n) / 2 - q)).Prime ∧
    prime n < primorial (prime n) / 2 - (primorial (prime n) / 2 - q) := by
  have hp : 5 ≤ prime n := by
    rw [← Nat.nth_prime_two_eq_five, prime]
    exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  have hodd := odd_half_primorial (show 2 ≤ prime n by omega)
  have he := (Nat.even_sub' hqM.le).mpr (iff_of_true hodd (hq.odd_of_ne_two (by omega)))
  have hsub : primorial (prime n) / 2 - (primorial (prime n) / 2 - q) = q := by omega
  exact ⟨by omega, he, hsub.symm ▸ hq, hsub.symm ▸ hpq⟩

/-- The finite interval problem through the final prime in the published OEIS table. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 5281 →
    ∃ q : ℕ, q.Prime ∧ primorial p / 2 - p ^ 2 < q ∧ q < primorial p / 2

/-- The short prime interval problem above the range of the published computation. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5281 < p →
    ∃ q : ℕ, q.Prime ∧ primorial p / 2 - p ^ 2 < q ∧ q < primorial p / 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399051.main := by
  intro hfinite htail n hn
  have hp : (prime n).Prime := Nat.prime_nth_prime _
  have hp5 : 5 ≤ prime n := by
    rw [← Nat.nth_prime_two_eq_five, prime]
    exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  by_cases he : prime n = 5
  · have hmem := offset_of_prime (n := n) (q := 13) hn (by decide)
      (by rw [he]; decide) (by rw [he]; decide)
    have hbound : a n ≤ primorial (prime n) / 2 - 13 := Nat.sInf_le hmem
    rw [he, show primorial 5 = 30 by decide] at hbound
    rw [he]
    exact lt_of_le_of_lt hbound (by decide)
  have hp7 : 7 ≤ prime n := by
    by_contra! hl
    have hp6 : prime n = 6 := by omega
    rw [hp6] at hp
    exact (by decide : ¬ Nat.Prime 6) hp
  obtain ⟨q, hq, hl, hu⟩ := if h : prime n ≤ 5281 then hfinite _ hp hp7 h
    else htail _ hp (Nat.lt_of_not_ge h)
  have hpq := (prime_lt_short_interval hp hp7).trans hl
  have hbound : a n ≤ primorial (prime n) / 2 - q := Nat.sInf_le (offset_of_prime hn hq hpq hu)
  omega

end OMA.R_oeis_a399051_R1
