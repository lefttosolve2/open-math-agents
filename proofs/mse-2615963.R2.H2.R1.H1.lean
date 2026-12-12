import OMAReductions.R_mse_2615963_R2_H2_R1
import Mathlib.Data.Nat.Squarefree

-- Step mse-2615963.R2.H2.R1.H1: hypothesis H1 of reduction mse-2615963.R2.H2.R1
-- Credit: @maovillalta
-- H1 := ∀ n : ℕ, 1<n → Odd n → ¬n.Prime → n.primeFactors.card ≤ 3 →     (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ¬(r:ℤ)*((r:ℤ)-1) ∣ ((n/r:ℕ):ℤ)-1) →     (∀ p : ℕ, p.Prime → p ∣ n →       (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1 ∨ (p:ℤ)*((p:ℤ)+1) ∣ ((n/p:ℕ):ℤ)+1) →     ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p-1 ∣ n-1 ∧ p+1 ∣ n-1

theorem OMA.solution : OMA.R_mse_2615963_R2_H2_R1.H1 := by
  intro n hn _hodd hnp hcard _hex hall
  exfalso
  have hn0 : n ≠ 0 := by omega
  have hsq : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hp2
    have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hp2
    have hpd : p ∣ n / p := (Nat.dvd_div_iff_mul_dvd hpn).mpr hp2
    have hpz : (p : ℤ) ∣ ((n / p : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hpd
    have hp1 : ¬ (p : ℤ) ∣ 1 := by
      intro h
      have := Int.le_of_dvd (by decide) h
      have := hp.two_le
      omega
    rcases hall p hp hpn with h | h
    · have hd : (p : ℤ) ∣ ((n / p : ℕ) : ℤ) - 1 := dvd_trans (dvd_mul_right _ _) h
      exact hp1 (by simpa using dvd_sub hpz hd)
    · have hd : (p : ℤ) ∣ ((n / p : ℕ) : ℤ) + 1 := dvd_trans (dvd_mul_right _ _) h
      exact hp1 (by simpa using dvd_sub hd hpz)
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  let q := n.primeFactors.max' hne
  have hqmem : q ∈ n.primeFactors := Finset.max'_mem _ hne
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hqmem
  have hdiv_gt : 1 < n / q := by
    by_contra hle
    have hle1 : n / q ≤ 1 := by omega
    have hpos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqn) hq.pos
    have heq1 : n / q = 1 := by omega
    have hnq : n = q := by
      calc n = q * (n / q) := (Nat.mul_div_cancel' hqn).symm
        _ = q := by rw [heq1, mul_one]
    exact hnp (hnq ▸ hq)
  have hlower : q * (q - 1) + 1 ≤ n / q := by
    have hq2 := hq.two_le
    rcases hall q hq hqn with h | h
    · have hpos : (0 : ℤ) < ((n / q : ℕ) : ℤ) - 1 := by omega
      have hle := Int.le_of_dvd hpos h
      zify [hq.one_lt.le] at hle ⊢
      linarith
    · have hpos : (0 : ℤ) < ((n / q : ℕ) : ℤ) + 1 := by omega
      have hle := Int.le_of_dvd hpos h
      zify [hq.one_lt.le] at hle ⊢
      nlinarith
  have hprod : ∏ x ∈ n.primeFactors, x = n := Nat.prod_primeFactors_of_squarefree hsq
  have hdiv_eq : n / q = ∏ x ∈ n.primeFactors.erase q, x := by
    have hmul := Finset.mul_prod_erase n.primeFactors (fun x => x) hqmem
    rw [hprod] at hmul
    calc n / q = (q * ∏ x ∈ n.primeFactors.erase q, x) / q := congrArg (· / q) hmul.symm
      _ = ∏ x ∈ n.primeFactors.erase q, x := Nat.mul_div_cancel_left _ hq.pos
  have hupper : n / q ≤ (q - 1) ^ 2 := by
    rw [hdiv_eq]
    have hle_pow : ∏ x ∈ n.primeFactors.erase q, x ≤ (q - 1) ^ (n.primeFactors.erase q).card := by
      calc ∏ x ∈ n.primeFactors.erase q, x
          ≤ ∏ _x ∈ n.primeFactors.erase q, (q - 1) := by
            apply Finset.prod_le_prod'
            intro x hx
            have hxmem := Finset.mem_erase.mp hx
            have hxle : x ≤ q := Finset.le_max' _ _ hxmem.2
            omega
        _ = (q - 1) ^ (n.primeFactors.erase q).card := Finset.prod_const _
    have hcard_er : (n.primeFactors.erase q).card ≤ 2 := by
      have := Finset.card_erase_add_one hqmem
      omega
    have hq1 : 1 ≤ q - 1 := by have := hq.two_le; omega
    exact hle_pow.trans (Nat.pow_le_pow_right hq1 hcard_er)
  have hq2 := hq.two_le
  have hcontra : q * (q - 1) + 1 ≤ (q - 1) ^ 2 := hlower.trans hupper
  zify [hq.one_lt.le] at hcontra
  nlinarith

