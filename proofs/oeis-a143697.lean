import OMAStatements.S_oeis_a143697
import Mathlib.Tactic

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a143697.main := by
  intro hGold n hn
  have hS_ne : {k | 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime}.Nonempty := hGold n hn
  have hk_mem := Nat.sInf_mem hS_ne
  set k0 := OMA.S_oeis_a143697.A082467 n
  have hk0_pos : 0 < k0 := hk_mem.1
  have hk0_lt : k0 < n := hk_mem.2.1
  have hpm : (n - k0).Prime := hk_mem.2.2.1
  have hpp : (n + k0).Prime := hk_mem.2.2.2
  have hpm_odd : Odd (n - k0) := by
    rcases hpm.eq_two_or_odd with h2 | hodd
    · exfalso
      have heven : 2 ∣ n + k0 := by omega
      have hge : 6 ≤ n + k0 := by omega
      rcases hpp.eq_one_or_self_of_dvd 2 heven with h1 | h2'
      · omega
      · omega
    · exact Nat.odd_iff.mpr hodd
  have hpp_odd : Odd (n + k0) := by
    rcases hpp.eq_two_or_odd with h2 | hodd
    · omega
    · exact Nat.odd_iff.mpr hodd
  have hsq_eq : k0 ^ 2 + (n - k0) * (n + k0) = n ^ 2 := by
    zify [hk0_lt.le]
    ring
  constructor
  · -- Part 1: a n = k0 ^ 2
    have hmem_a : k0 ^ 2 ∈ {m | ∃ k p q : ℕ, m = k ^ 2 ∧ p.Prime ∧ q.Prime ∧
        Odd p ∧ Odd q ∧ p < q ∧ k ^ 2 + p * q = n ^ 2} :=
      ⟨k0, n - k0, n + k0, rfl, hpm, hpp, hpm_odd, hpp_odd, by omega, hsq_eq⟩
    apply le_antisymm
    · exact Nat.sInf_le hmem_a
    · apply le_csInf ⟨k0 ^ 2, hmem_a⟩
      rintro m ⟨k, p, q, rfl, hp, hq, _, _, hpq, hsum⟩
      have hk_le_n : k ≤ n := by nlinarith
      have hprod : (n - k) * (n + k) = p * q := by
        zify [hk_le_n] at hsum ⊢
        linarith
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0' : k = 0 := by omega
        rw [hk0'] at hprod
        simp at hprod
        have h1 : n ∣ p * q := ⟨n, hprod.symm⟩
        rcases hp.dvd_mul.mp (show p ∣ n * n from ⟨q, hprod⟩) with hpn | hpn
        · have hqn : q ∣ n := by
            rcases hq.dvd_mul.mp (show q ∣ n * n from ⟨p, by linarith⟩) with h | h <;> exact h
          have hpq_dvd : p * q ∣ n := (Nat.coprime_primes hp hq).mpr hpq.ne |>.mul_dvd_of_dvd_of_dvd hpn hqn
          have hle : p * q ≤ n := Nat.le_of_dvd (by omega) hpq_dvd
          nlinarith [hp.two_le, hq.two_le]
        · have hqn : q ∣ n := by
            rcases hq.dvd_mul.mp (show q ∣ n * n from ⟨p, by linarith⟩) with h | h <;> exact h
          have hpq_dvd : p * q ∣ n := (Nat.coprime_primes hp hq).mpr hpq.ne |>.mul_dvd_of_dvd_of_dvd hpn hqn
          have hle : p * q ≤ n := Nat.le_of_dvd (by omega) hpq_dvd
          nlinarith [hp.two_le, hq.two_le]
      have hk_lt_n : k < n := by
        by_contra hge
        have : n - k = 0 := by omega
        rw [this, zero_mul] at hprod
        have : 0 < p * q := mul_pos hp.pos hq.pos
        omega
      by_cases h1 : n - k = 1
      · -- Then k = n - 1, while k0 ≤ n - 2 (since n - k0 ≥ 2)
        have hle2 : k0 ≤ k := by have := hpm.two_le; omega
        exact Nat.pow_le_pow_left hle2 2
      · -- Then 1 < n - k < n + k and (n - k) * (n + k) = p * q with p < q prime
        -- So n - k = p and n + k = q!
        have hp_dvd : p ∣ (n - k) * (n + k) := ⟨q, hprod⟩
        have hnk_prime : (n - k).Prime ∧ (n + k).Prime := by
          rcases hp.dvd_mul.mp hp_dvd with ⟨a, ha⟩ | ⟨a, ha⟩
          · have hqa : a * (n + k) = q := by
              have : p * (a * (n + k)) = p * q := by rw [← mul_assoc, ← ha, hprod]
              exact Nat.eq_of_mul_eq_mul_left hp.pos this
            rcases hq.eq_one_or_self_of_dvd a ⟨n + k, hqa.symm⟩ with rfl | rfl
            · rw [mul_one] at ha; rw [one_mul] at hqa
              exact ⟨ha ▸ hp, hqa ▸ hq⟩
            · have : n + k = 1 := by nlinarith [hq.pos]
              omega
          · have hqa : (n - k) * a = q := by
              have : p * ((n - k) * a) = p * q := by
                calc p * ((n - k) * a) = (n - k) * (p * a) := by ring
                  _ = (n - k) * (n + k) := by rw [← ha]
                  _ = p * q := hprod
              exact Nat.eq_of_mul_eq_mul_left hp.pos this
            rcases hq.eq_one_or_self_of_dvd (n - k) ⟨a, hqa.symm⟩ with h_one | h_eq
            · exact absurd h_one h1
            · rw [h_eq] at hqa
              have ha1 : a = 1 := by nlinarith [hq.pos]
              rw [ha1, mul_one] at ha
              omega
        have hk0_le : k0 ≤ k := Nat.sInf_le ⟨hk_pos, hk_lt_n, hnk_prime.1, hnk_prime.2⟩
        exact Nat.pow_le_pow_left hk0_le 2
  · -- Part 2: A078587 n = n - k0
    have hP_ne : {p | p < n ∧ p.Prime ∧ (2 * n - p).Prime}.Nonempty :=
      ⟨n - k0, by omega, hpm, by rwa [show 2 * n - (n - k0) = n + k0 by omega]⟩
    have hP_bdd : BddAbove {p | p < n ∧ p.Prime ∧ (2 * n - p).Prime} :=
      ⟨n, fun p hp => hp.1.le⟩
    apply le_antisymm
    · apply csSup_le hP_ne
      rintro p ⟨hp_lt, hp, hp2⟩
      have hkn : n - p ∈ {k | 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime} := by
        have hp2 : 2 ≤ p := hp.two_le
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rwa [show n - (n - p) = p by omega]
        · rwa [show n + (n - p) = 2 * n - p by omega]
      have hk0_le : k0 ≤ n - p := Nat.sInf_le hkn
      omega
    · exact le_csSup hP_bdd ⟨by omega, hpm, by rwa [show 2 * n - (n - k0) = n + k0 by omega]⟩
