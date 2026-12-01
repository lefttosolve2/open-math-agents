import OMAStatements.S_mo_358880

open OMA.S_mo_358880

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358880.main) := by
  classical
  intro H
  obtain ⟨c, hc, hev⟩ := H 1 2 0 (by decide) (by decide)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / c)
  obtain ⟨x, hx, hnx⟩ := (hev.and (Filter.tendsto_atTop.mp Nat.tendsto_primeCounting n)).exists
  have heq : x.primeCounting = primeCount x := Nat.count_eq_card_filter_range Nat.Prime (x+1)
  rw [heq] at hnx
  have hhit : hitCount 1 2 0 x ≤ 1 := by
    unfold hitCount
    calc
      _ ≤ ({2} : Finset ℕ).card := by
        apply Finset.card_le_card
        intro p hp
        obtain ⟨hprime, i, _, hd⟩ := (Finset.mem_filter.mp hp).2
        norm_num at hd
        have hd' : p ∣ 2 ^ i := by exact_mod_cast hd
        simpa using (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow hd')
      _ = 1 := by simp
  have ht : (1 : ℝ) < (n : ℝ) * c := (div_lt_iff₀ hc).mp hn
  have hle : (n : ℝ) ≤ primeCount x := by exact_mod_cast hnx
  have hle' : (hitCount 1 2 0 x : ℝ) ≤ 1 := by exact_mod_cast hhit
  nlinarith [mul_le_mul_of_nonneg_left hle hc.le]
