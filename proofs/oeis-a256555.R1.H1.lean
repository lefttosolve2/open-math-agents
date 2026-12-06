import OMAReductions.R_oeis_a256555_R1

namespace OMA.P_oeis_a256555_R1_H1

open OMA.S_oeis_a256555

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private def isPrime3100 (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 55) : d ∈ smallPrimes := by
  have hd2 : 2 ≤ d := hd.two_le
  interval_cases d
  all_goals first | (exact absurd hd (by decide)) | (simp [smallPrimes])

private lemma isPrime3100_sound {v : ℕ} (hv : v ≤ 3100) (h : isPrime3100 v = true) : v.Prime := by
  simp only [isPrime3100, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨hv2, hall⟩ := h
  by_contra hnp
  have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
  have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
    rw [heq] at hd_prime; exact hnp hd_prime)
  have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : v.minFac ≤ 55 := by nlinarith
  have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
  rcases hall v.minFac hd_mem with heq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def hasPrimeIn (m u : ℕ) : Bool :=
  (List.range m).any (fun r => isPrime3100 (m * u + r))

private lemma mem_S_of_hasPrimeIn {m u : ℕ} (hm : m ≤ 30) (hu : u ≤ 100)
    (h : hasPrimeIn m u = true) : u ∈ S m := by
  unfold hasPrimeIn at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, hp_b⟩ := h
  rw [List.mem_range] at hr
  have hp : (m * u + r).Prime := isPrime3100_sound (by nlinarith) hp_b
  refine ⟨m * u + r, hp, ?_⟩
  have hdiv : (m * u + r) / m = u := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
  exact hdiv.symm

private def checkM (m : ℕ) : Bool :=
  (List.range 101).all fun n =>
    decide (n = 0) ||
      (List.range (n + 1)).any fun u =>
        decide (u ≠ n - u) && hasPrimeIn m u && hasPrimeIn m (n - u)

private def checkAll : Bool :=
  (List.range 31).all fun m => decide (m ≤ 2) || checkM m

set_option maxRecDepth 4000 in
private lemma checkAll_eq : checkAll = true := by rfl

end OMA.P_oeis_a256555_R1_H1

theorem OMA.solution : OMA.R_oeis_a256555_R1.H1 := by
  intro m hm2 hm30 n hn0 hn100
  have hchk := OMA.P_oeis_a256555_R1_H1.checkAll_eq
  unfold OMA.P_oeis_a256555_R1_H1.checkAll at hchk
  rw [List.all_eq_true] at hchk
  have hm := hchk m (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hm
  rcases hm with hle2 | hcm
  · omega
  · unfold OMA.P_oeis_a256555_R1_H1.checkM at hcm
    rw [List.all_eq_true] at hcm
    have hn := hcm n (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
      List.mem_range] at hn
    rcases hn with h0 | ⟨u, hu_lt, ⟨hne, hpu⟩, hpv⟩
    · omega
    · refine ⟨u, n - u,
        OMA.P_oeis_a256555_R1_H1.mem_S_of_hasPrimeIn hm30 (by omega) hpu,
        OMA.P_oeis_a256555_R1_H1.mem_S_of_hasPrimeIn hm30 (by omega) hpv,
        hne, by omega⟩
