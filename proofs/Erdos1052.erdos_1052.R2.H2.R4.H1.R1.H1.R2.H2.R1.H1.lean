import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H1.R2.H2.R1.H1: strong induction on n: the weighted products over the odd primes of T n are multiplicative, and an odd prime p expands through p+1 = 2m
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2_H2_R1.H1 := by
  intro T h2 hp n hn
  show n * (∏ p ∈ (T n).primeFactors.erase 2, (p+1)^(T n).factorization p) = 2^(T n).factorization 2 * (∏ p ∈ (T n).primeFactors.erase 2, p^(T n).factorization p)
  obtain ⟨P, hP⟩ : ∃ P : (ℕ → ℕ) → ℕ → ℕ, ∀ g m, P g m = ∏ p ∈ m.primeFactors.erase 2, g p ^ m.factorization p := ⟨fun g m => ∏ p ∈ m.primeFactors.erase 2, g p ^ m.factorization p, fun g m => rfl⟩
  have hPmul : ∀ (g : ℕ → ℕ) (m1 m2 : ℕ), m1 ≠ 0 → m2 ≠ 0 → P g (m1 * m2) = P g m1 * P g m2 := by
    intro g m1 m2 h1 h2'
    have hext : ∀ m : ℕ, m.primeFactors.erase 2 ⊆ (m1*m2).primeFactors.erase 2 → ∏ p ∈ m.primeFactors.erase 2, g p ^ m.factorization p = ∏ p ∈ (m1*m2).primeFactors.erase 2, g p ^ m.factorization p := by
      intro m hsub
      apply Finset.prod_subset hsub
      intro p hp' hnp
      have h0 : p ∉ m.primeFactors := fun h => hnp (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hp').1, h⟩)
      have h1' : m.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact h0
      rw [h1', pow_zero]
    have s1 : m1.primeFactors.erase 2 ⊆ (m1*m2).primeFactors.erase 2 := Finset.erase_subset_erase 2 (Nat.primeFactors_mono (dvd_mul_right m1 m2) (Nat.mul_ne_zero h1 h2'))
    have s2 : m2.primeFactors.erase 2 ⊆ (m1*m2).primeFactors.erase 2 := Finset.erase_subset_erase 2 (Nat.primeFactors_mono (dvd_mul_left m2 m1) (Nat.mul_ne_zero h1 h2'))
    rw [hP, hP, hP, hext m1 s1, hext m2 s2, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.factorization_mul h1 h2', Finsupp.add_apply, pow_add]
  have hv2mul : ∀ m1 m2 : ℕ, m1 ≠ 0 → m2 ≠ 0 → (m1 * m2).factorization 2 = m1.factorization 2 + m2.factorization 2 := by
    intro m1 m2 h1 h2'
    rw [Nat.factorization_mul h1 h2', Finsupp.add_apply]
  have hP1 : ∀ g : ℕ → ℕ, P g 1 = 1 := by
    intro g
    rw [hP]
    simp
  have hP2 : ∀ g : ℕ → ℕ, P g 2 = 1 := by
    intro g
    rw [hP, Nat.Prime.primeFactors Nat.prime_two]
    simp
  have hPp : ∀ (g : ℕ → ℕ) (p : ℕ), p.Prime → 3 ≤ p → P g p = g p := by
    intro g p hpp h3
    have hne : (2:ℕ) ≠ p := by omega
    rw [hP, Nat.Prime.primeFactors hpp, Finset.erase_eq_of_notMem (by simpa using hne), Finset.prod_singleton, Nat.Prime.factorization_self hpp, pow_one]
  have hv2p : ∀ p : ℕ, p.Prime → 3 ≤ p → p.factorization 2 = 0 := by
    intro p hpp h3
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have h0 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).1 hd
    omega
  have hv22 : (2:ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  have main : ∀ k : ℕ, 0 < k → T k ≠ 0 ∧ k * P (fun p => p + 1) (T k) = 2 ^ (T k).factorization 2 * P (fun p => p) (T k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · have hk1 : k = 1 := by omega
        subst hk1
        rw [map_one, hP1, hP1]
        refine ⟨one_ne_zero, ?_⟩
        simp
      · by_cases hpr : k.Prime
        · rcases Nat.lt_or_ge k 3 with h3 | h3
          · have hk2' : k = 2 := by omega
            subst hk2'
            rw [h2, hP2, hP2, hv22]
            exact ⟨two_ne_zero, by norm_num⟩
          · have hodd : k % 2 = 1 := by
              rcases hpr.eq_two_or_odd with h | h <;> omega
            obtain ⟨m, hm⟩ : ∃ m, 1 + k = 2 * m := ⟨(1 + k) / 2, by omega⟩
            have hm0 : 0 < m := by omega
            have hmk : m < k := by omega
            obtain ⟨hTm0, hEm⟩ := ih m hmk hm0
            have hTk : T k = k * (2 * T m) := by
              rw [hp k hpr h3, hm, map_mul, h2]
            have h2T : 2 * T m ≠ 0 := Nat.mul_ne_zero two_ne_zero hTm0
            have hk0 : k ≠ 0 := by omega
            refine ⟨by rw [hTk]; exact Nat.mul_ne_zero hk0 h2T, ?_⟩
            rw [hTk, hPmul _ k (2 * T m) hk0 h2T, hPmul _ 2 (T m) two_ne_zero hTm0, hPmul _ k (2 * T m) hk0 h2T, hPmul _ 2 (T m) two_ne_zero hTm0, hv2mul k (2 * T m) hk0 h2T, hv2mul 2 (T m) two_ne_zero hTm0, hPp _ k hpr h3, hPp _ k hpr h3, hP2, hP2, hv2p k hpr h3, hv22]
            show k * ((k + 1) * (1 * P (fun p => p + 1) (T m))) = 2 ^ (0 + (1 + (T m).factorization 2)) * (k * (1 * P (fun p => p) (T m)))
            have hk1 : k + 1 = 2 * m := by omega
            rw [hk1, zero_add, pow_add, pow_one]
            obtain ⟨A, hA⟩ : ∃ A, A = P (fun p => p + 1) (T m) := ⟨_, rfl⟩
            obtain ⟨B, hB⟩ : ∃ B, B = P (fun p => p) (T m) := ⟨_, rfl⟩
            obtain ⟨E, hE⟩ : ∃ E, E = 2 ^ (T m).factorization 2 := ⟨_, rfl⟩
            rw [← hA, ← hB, ← hE] at hEm
            rw [← hA, ← hB, ← hE]
            calc k * (2 * m * (1 * A)) = 2 * k * (m * A) := by ring
              _ = 2 * k * (E * B) := by rw [hEm]
              _ = 2 * E * (k * (1 * B)) := by ring
        · obtain ⟨a, ha_dvd, ha2, hak⟩ := (Nat.not_prime_iff_exists_dvd_lt hk2).1 hpr
          obtain ⟨b, hb⟩ := ha_dvd
          have ha0 : 0 < a := by omega
          have hb0 : 0 < b := by
            rcases Nat.eq_zero_or_pos b with h | h
            · rw [h, Nat.mul_zero] at hb
              omega
            · exact h
          have hbk : b < k := by
            rw [hb]
            nlinarith
          obtain ⟨hTa0, hEa⟩ := ih a hak ha0
          obtain ⟨hTb0, hEb⟩ := ih b hbk hb0
          have hTk : T k = T a * T b := by rw [hb, map_mul]
          refine ⟨by rw [hTk]; exact Nat.mul_ne_zero hTa0 hTb0, ?_⟩
          rw [hTk, hPmul _ (T a) (T b) hTa0 hTb0, hPmul _ (T a) (T b) hTa0 hTb0, hv2mul (T a) (T b) hTa0 hTb0, pow_add, hb]
          calc a * b * (P (fun p => p + 1) (T a) * P (fun p => p + 1) (T b)) = (a * P (fun p => p + 1) (T a)) * (b * P (fun p => p + 1) (T b)) := by ring
            _ = (2 ^ (T a).factorization 2 * P (fun p => p) (T a)) * (2 ^ (T b).factorization 2 * P (fun p => p) (T b)) := by rw [hEa, hEb]
            _ = 2 ^ (T a).factorization 2 * 2 ^ (T b).factorization 2 * (P (fun p => p) (T a) * P (fun p => p) (T b)) := by ring
  have hfin := (main n hn).2
  simp only [hP] at hfin
  exact hfin
