import OMAReductions.R_oeis_a394258_R1
import Mathlib

/-! For `q = 31, 89, 479, 4603` with next primes `37, 97, 487, 4621`, the fibre of `q` lies in
`(q, q']`: if `m ≤ q` the largest prime below `m` is below `q`, and if `m > q'` it is at least `q'`.
In that interval exactly two numbers are prime-complete (`32, 36`; `90, 96`; `480, 486`;
`4608, 4620`); every other one has a prime factor `P` and a smaller prime not dividing it. -/

namespace OMA.Helpers.A394258H2

theorem pc_32 : OMA.S_oeis_a394258.PrimeComplete 32 := by
  refine ⟨by norm_num, fun p r hp hr hrp hpm => ?_⟩
  have hp' : p ∈ Nat.primeFactorsList 32 := (Nat.mem_primeFactorsList (by norm_num)).mpr ⟨hp, hpm⟩
  have hP : p ≤ 2 := by
    simp only [Nat.primeFactorsList_ofNat] at hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    omega
  have hr' : r ≤ 2 := le_trans hrp hP
  interval_cases r <;> first | (norm_num at hr; done) | norm_num

theorem pc_36 : OMA.S_oeis_a394258.PrimeComplete 36 := by
  refine ⟨by norm_num, fun p r hp hr hrp hpm => ?_⟩
  have hp' : p ∈ Nat.primeFactorsList 36 := (Nat.mem_primeFactorsList (by norm_num)).mpr ⟨hp, hpm⟩
  have hP : p ≤ 3 := by
    simp only [Nat.primeFactorsList_ofNat] at hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    omega
  have hr' : r ≤ 3 := le_trans hrp hP
  interval_cases r <;> first | (norm_num at hr; done) | norm_num

theorem prev_31 (m : ℕ) (h1 : 31 < m) (h2 : m ≤ 37) : OMA.S_oeis_a394258.prevPrime m = 31 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨by norm_num, h1⟩, fun p hp => ?_⟩
  obtain ⟨hp, hpm⟩ := hp
  by_contra hc
  have h3 : 31 < p := by omega
  have h4 : p < 37 := by omega
  interval_cases p <;> norm_num at hp

theorem fib_31 : OMA.S_oeis_a394258.fiber 31 = {32, 36} := by
  ext m
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h2, hpc, hprev⟩
    have hlo : 31 < m := by
      by_contra hc
      have hne : ({p : ℕ | p.Prime ∧ p < m}).Nonempty := ⟨2, Nat.prime_two, h2⟩
      have hbdd : BddAbove {p : ℕ | p.Prime ∧ p < m} := ⟨m, fun p hp => le_of_lt hp.2⟩
      have hmem := Nat.sSup_mem hne hbdd
      unfold OMA.S_oeis_a394258.prevPrime at hprev
      rw [hprev] at hmem
      have := hmem.2
      omega
    have hhi : m ≤ 37 := by
      by_contra hc
      have hbdd : BddAbove {p : ℕ | p.Prime ∧ p < m} := ⟨m, fun p hp => le_of_lt hp.2⟩
      have hle : 37 ≤ sSup {p : ℕ | p.Prime ∧ p < m} := le_csSup hbdd ⟨by norm_num, by omega⟩
      unfold OMA.S_oeis_a394258.prevPrime at hprev
      rw [hprev] at hle
      omega
    interval_cases m
    · exact Or.inl rfl
    · exact absurd (hpc.2 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 17 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact Or.inr rfl
    · exact absurd (hpc.2 37 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, pc_32, prev_31 _ (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, pc_36, prev_31 _ (by norm_num) (by norm_num)⟩

theorem pc_90 : OMA.S_oeis_a394258.PrimeComplete 90 := by
  refine ⟨by norm_num, fun p r hp hr hrp hpm => ?_⟩
  have hp' : p ∈ Nat.primeFactorsList 90 := (Nat.mem_primeFactorsList (by norm_num)).mpr ⟨hp, hpm⟩
  have hP : p ≤ 5 := by
    simp only [Nat.primeFactorsList_ofNat] at hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    omega
  have hr' : r ≤ 5 := le_trans hrp hP
  interval_cases r <;> first | (norm_num at hr; done) | norm_num

theorem pc_96 : OMA.S_oeis_a394258.PrimeComplete 96 := by
  refine ⟨by norm_num, fun p r hp hr hrp hpm => ?_⟩
  have hp' : p ∈ Nat.primeFactorsList 96 := (Nat.mem_primeFactorsList (by norm_num)).mpr ⟨hp, hpm⟩
  have hP : p ≤ 3 := by
    simp only [Nat.primeFactorsList_ofNat] at hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    omega
  have hr' : r ≤ 3 := le_trans hrp hP
  interval_cases r <;> first | (norm_num at hr; done) | norm_num

theorem prev_89 (m : ℕ) (h1 : 89 < m) (h2 : m ≤ 97) : OMA.S_oeis_a394258.prevPrime m = 89 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨by norm_num, h1⟩, fun p hp => ?_⟩
  obtain ⟨hp, hpm⟩ := hp
  by_contra hc
  have h3 : 89 < p := by omega
  have h4 : p < 97 := by omega
  interval_cases p <;> norm_num at hp

theorem fib_89 : OMA.S_oeis_a394258.fiber 89 = {90, 96} := by
  ext m
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h2, hpc, hprev⟩
    have hlo : 89 < m := by
      by_contra hc
      have hne : ({p : ℕ | p.Prime ∧ p < m}).Nonempty := ⟨2, Nat.prime_two, h2⟩
      have hbdd : BddAbove {p : ℕ | p.Prime ∧ p < m} := ⟨m, fun p hp => le_of_lt hp.2⟩
      have hmem := Nat.sSup_mem hne hbdd
      unfold OMA.S_oeis_a394258.prevPrime at hprev
      rw [hprev] at hmem
      have := hmem.2
      omega
    have hhi : m ≤ 97 := by
      by_contra hc
      have hbdd : BddAbove {p : ℕ | p.Prime ∧ p < m} := ⟨m, fun p hp => le_of_lt hp.2⟩
      have hle : 97 ≤ sSup {p : ℕ | p.Prime ∧ p < m} := le_csSup hbdd ⟨by norm_num, by omega⟩
      unfold OMA.S_oeis_a394258.prevPrime at hprev
      rw [hprev] at hle
      omega
    interval_cases m
    · exact Or.inl rfl
    · exact absurd (hpc.2 13 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 23 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 31 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 47 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact Or.inr rfl
    · exact absurd (hpc.2 97 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, pc_90, prev_89 _ (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, pc_96, prev_89 _ (by norm_num) (by norm_num)⟩

theorem pc_480 : OMA.S_oeis_a394258.PrimeComplete 480 := by
  refine ⟨by norm_num, fun p r hp hr hrp hpm => ?_⟩
  have hp' : p ∈ Nat.primeFactorsList 480 := (Nat.mem_primeFactorsList (by norm_num)).mpr ⟨hp, hpm⟩
  have hP : p ≤ 5 := by
    simp only [Nat.primeFactorsList_ofNat] at hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    omega
  have hr' : r ≤ 5 := le_trans hrp hP
  interval_cases r <;> first | (norm_num at hr; done) | norm_num

theorem pc_486 : OMA.S_oeis_a394258.PrimeComplete 486 := by
  refine ⟨by norm_num, fun p r hp hr hrp hpm => ?_⟩
  have hp' : p ∈ Nat.primeFactorsList 486 := (Nat.mem_primeFactorsList (by norm_num)).mpr ⟨hp, hpm⟩
  have hP : p ≤ 3 := by
    simp only [Nat.primeFactorsList_ofNat] at hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    omega
  have hr' : r ≤ 3 := le_trans hrp hP
  interval_cases r <;> first | (norm_num at hr; done) | norm_num

theorem prev_479 (m : ℕ) (h1 : 479 < m) (h2 : m ≤ 487) : OMA.S_oeis_a394258.prevPrime m = 479 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨by norm_num, h1⟩, fun p hp => ?_⟩
  obtain ⟨hp, hpm⟩ := hp
  by_contra hc
  have h3 : 479 < p := by omega
  have h4 : p < 487 := by omega
  interval_cases p <;> norm_num at hp

theorem fib_479 : OMA.S_oeis_a394258.fiber 479 = {480, 486} := by
  ext m
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h2, hpc, hprev⟩
    have hlo : 479 < m := by
      by_contra hc
      have hne : ({p : ℕ | p.Prime ∧ p < m}).Nonempty := ⟨2, Nat.prime_two, h2⟩
      have hbdd : BddAbove {p : ℕ | p.Prime ∧ p < m} := ⟨m, fun p hp => le_of_lt hp.2⟩
      have hmem := Nat.sSup_mem hne hbdd
      unfold OMA.S_oeis_a394258.prevPrime at hprev
      rw [hprev] at hmem
      have := hmem.2
      omega
    have hhi : m ≤ 487 := by
      by_contra hc
      have hbdd : BddAbove {p : ℕ | p.Prime ∧ p < m} := ⟨m, fun p hp => le_of_lt hp.2⟩
      have hle : 487 ≤ sSup {p : ℕ | p.Prime ∧ p < m} := le_csSup hbdd ⟨by norm_num, by omega⟩
      unfold OMA.S_oeis_a394258.prevPrime at hprev
      rw [hprev] at hle
      omega
    interval_cases m
    · exact Or.inl rfl
    · exact absurd (hpc.2 37 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 241 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 23 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 11 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 97 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact Or.inr rfl
    · exact absurd (hpc.2 487 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, pc_480, prev_479 _ (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, pc_486, prev_479 _ (by norm_num) (by norm_num)⟩

theorem pc_4608 : OMA.S_oeis_a394258.PrimeComplete 4608 := by
  refine ⟨by norm_num, fun p r hp hr hrp hpm => ?_⟩
  have hp' : p ∈ Nat.primeFactorsList 4608 := (Nat.mem_primeFactorsList (by norm_num)).mpr ⟨hp, hpm⟩
  have hP : p ≤ 3 := by
    simp only [Nat.primeFactorsList_ofNat] at hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    omega
  have hr' : r ≤ 3 := le_trans hrp hP
  interval_cases r <;> first | (norm_num at hr; done) | norm_num

theorem pc_4620 : OMA.S_oeis_a394258.PrimeComplete 4620 := by
  refine ⟨by norm_num, fun p r hp hr hrp hpm => ?_⟩
  have hp' : p ∈ Nat.primeFactorsList 4620 := (Nat.mem_primeFactorsList (by norm_num)).mpr ⟨hp, hpm⟩
  have hP : p ≤ 11 := by
    simp only [Nat.primeFactorsList_ofNat] at hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    omega
  have hr' : r ≤ 11 := le_trans hrp hP
  interval_cases r <;> first | (norm_num at hr; done) | norm_num

theorem prev_4603 (m : ℕ) (h1 : 4603 < m) (h2 : m ≤ 4621) : OMA.S_oeis_a394258.prevPrime m = 4603 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨by norm_num, h1⟩, fun p hp => ?_⟩
  obtain ⟨hp, hpm⟩ := hp
  by_contra hc
  have h3 : 4603 < p := by omega
  have h4 : p < 4621 := by omega
  interval_cases p <;> norm_num at hp

theorem fib_4603 : OMA.S_oeis_a394258.fiber 4603 = {4608, 4620} := by
  ext m
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h2, hpc, hprev⟩
    have hlo : 4603 < m := by
      by_contra hc
      have hne : ({p : ℕ | p.Prime ∧ p < m}).Nonempty := ⟨2, Nat.prime_two, h2⟩
      have hbdd : BddAbove {p : ℕ | p.Prime ∧ p < m} := ⟨m, fun p hp => le_of_lt hp.2⟩
      have hmem := Nat.sSup_mem hne hbdd
      unfold OMA.S_oeis_a394258.prevPrime at hprev
      rw [hprev] at hmem
      have := hmem.2
      omega
    have hhi : m ≤ 4621 := by
      by_contra hc
      have hbdd : BddAbove {p : ℕ | p.Prime ∧ p < m} := ⟨m, fun p hp => le_of_lt hp.2⟩
      have hle : 4621 ≤ sSup {p : ℕ | p.Prime ∧ p < m} := le_csSup hbdd ⟨by norm_num, by omega⟩
      unfold OMA.S_oeis_a394258.prevPrime at hprev
      rw [hprev] at hle
      omega
    interval_cases m
    · exact absurd (hpc.2 1151 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 307 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 47 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 271 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact Or.inl rfl
    · exact absurd (hpc.2 419 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 461 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 53 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 1153 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 659 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 769 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 71 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 577 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 2309 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 149 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact Or.inr rfl
    · exact absurd (hpc.2 4621 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, pc_4608, prev_4603 _ (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, pc_4620, prev_4603 _ (by norm_num) (by norm_num)⟩

end OMA.Helpers.A394258H2

open OMA.Helpers.A394258H2 in
theorem OMA.solution : OMA.R_oeis_a394258_R1.H2 := by
  rintro q (rfl | rfl | rfl | rfl)
  · rw [fib_31]; exact Set.ncard_pair (by norm_num)
  · rw [fib_89]; exact Set.ncard_pair (by norm_num)
  · rw [fib_479]; exact Set.ncard_pair (by norm_num)
  · rw [fib_4603]; exact Set.ncard_pair (by norm_num)
