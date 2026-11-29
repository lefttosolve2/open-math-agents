import OMAStatements.S_mo_413105
import Mathlib

theorem OMA.mo413105_pow_of_pf {n p : ℕ} (hn : n ≠ 0) (hpf : n.primeFactors = {p}) :
    ∃ k, n = p ^ k := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn (fun {d} hd hdn => ?_)⟩
  have hmem : d ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hd, hdn, hn⟩
  rw [hpf] at hmem
  simpa using hmem

theorem OMA.mo413105_three_mod (b : ℕ) :
    3 ^ b % 80 = 1 ∨ 3 ^ b % 80 = 3 ∨ 3 ^ b % 80 = 9 ∨ 3 ^ b % 80 = 27 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h | h <;> rw [h] <;> norm_num

theorem OMA.mo413105_two_cases (a : ℕ) :
    2 ^ a = 1 ∨ 2 ^ a = 2 ∨ 2 ^ a = 4 ∨ 2 ^ a = 8 ∨ 2 ^ a % 16 = 0 := by
  rcases Nat.lt_or_ge a 4 with h | h
  · interval_cases a <;> simp
  · right; right; right; right
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add]
    simp

theorem OMA.mo413105_two_mod5 (a : ℕ) : 2 ^ a % 5 ≠ 0 := by
  intro h
  have h5 : 5 ∣ 2 ^ a := Nat.dvd_of_mod_eq_zero h
  have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h5)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_413105.main := by
  refine ⟨?_, ?_, ?_⟩
  · ext n
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨k, hk⟩ := OMA.mo413105_pow_of_pf (by omega) h2
      obtain ⟨m, hm⟩ := OMA.mo413105_pow_of_pf (by omega) h3
      have A := OMA.mo413105_three_mod m
      have B := OMA.mo413105_two_cases k
      have C := OMA.mo413105_two_mod5 k
      omega
    · rintro (rfl | rfl)
      · exact ⟨by norm_num, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors⟩
      · refine ⟨by norm_num, ?_, ?_⟩
        · rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
          exact Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two
        · rw [show (8 + 1 : ℕ) = 3 ^ 2 by norm_num]
          exact Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three
  · ext n
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨m, hm⟩ := OMA.mo413105_pow_of_pf (by omega) h2
      obtain ⟨k, hk⟩ := OMA.mo413105_pow_of_pf (by omega) h3
      have A := OMA.mo413105_three_mod m
      have B := OMA.mo413105_two_cases k
      omega
    · rintro rfl
      refine ⟨by norm_num, Nat.prime_three.primeFactors, ?_⟩
      rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num]
      exact Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two
  · intro n hn
    simp only [Nat.mem_primeFactors, Nat.prime_two, true_and, ne_eq]
    constructor
    · rintro ⟨h, -⟩ ⟨h', -⟩
      omega
    · intro h
      refine ⟨?_, by omega⟩
      by_contra h2
      exact h ⟨by omega, by omega⟩
