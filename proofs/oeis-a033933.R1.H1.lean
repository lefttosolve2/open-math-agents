import OMAReductions.R_oeis_a033933_R1

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- Sketch: suppose m is not 1, not prime and m < (n+1)^2. Then m is not 0 (n! is not prime,
-- as 2 and 3 divide it), so p = minFac m is a prime with p^2 ≤ m, hence p ≤ n and p divides n!.
-- Then p divides the prime n! - m, so n! - m = p ≤ n and n! ≤ m + n < (n+1)^2 + n.
-- For n ≥ 5 this contradicts n! ≥ (n+1)^2 + n (induction); for n = 3, 4 the offset 1 already
-- works (5 and 23 are prime), so minimality gives m ≤ 1.

namespace OMAProof.A033933H1

theorem fact_big : ∀ n : ℕ, 5 ≤ n → (n + 1) ^ 2 + n ≤ n.factorial := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    nlinarith

end OMAProof.A033933H1

theorem OMA.solution : OMA.R_oeis_a033933_R1.H1 := by
  intro n m hn ⟨hm, hmin⟩
  simp only [Set.mem_setOf_eq] at hm
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, hnp, hlt⟩ := hcon
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [Nat.sub_zero] at hm
    have h2 : 2 ∣ n.factorial := Nat.dvd_factorial (by norm_num) (by omega)
    have h3 : 3 ∣ n.factorial := Nat.dvd_factorial (by norm_num) (by omega)
    have e2 := (Nat.Prime.eq_one_or_self_of_dvd hm 2 h2)
    have e3 := (Nat.Prime.eq_one_or_self_of_dvd hm 3 h3)
    omega
  have hle : m ≤ n.factorial := by
    by_contra h
    push Not at h
    rw [Nat.sub_eq_zero_of_le h.le] at hm
    exact Nat.not_prime_zero hm
  have hm2 : 2 ≤ m := by omega
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hpn : m.minFac ≤ n := by
    by_contra h
    push Not at h
    have : (n + 1) ^ 2 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left h 2
    omega
  have hpf : m.minFac ∣ n.factorial := Nat.dvd_factorial hp.pos hpn
  have hpd : m.minFac ∣ n.factorial - m := Nat.dvd_sub hpf (Nat.minFac_dvd m)
  have heq := Nat.Prime.eq_one_or_self_of_dvd hm _ hpd
  have hp1 : m.minFac ≠ 1 := hp.one_lt.ne'
  have hq : n.factorial - m = m.minFac := by
    rcases heq with h | h
    · exact absurd h hp1
    · exact h.symm
  rcases (show n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with h | h | h
  · subst h
    have : m ≤ 1 := hmin (show (Nat.factorial 3 - 1).Prime by norm_num [Nat.factorial])
    omega
  · subst h
    have : m ≤ 1 := hmin (show (Nat.factorial 4 - 1).Prime by norm_num [Nat.factorial])
    omega
  · have hb := OMAProof.A033933H1.fact_big n h
    omega
