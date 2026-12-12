import OMAReductions.R_oeis_a159578_R1

-- Step oeis-a159578.R1.H2: hypothesis H2 of reduction oeis-a159578.R1
-- Credit: @thehalvo
-- H2 := ∀ k : ℕ, 0 < k → Squarefree (primeSum k) →     (∀ p : ℕ, p.Prime → p ∣ primeSum k → p < Nat.nth Nat.Prime k) →     primeSum k ∣ primeProduct k

open OMA.S_oeis_a159578 OMA.R_oeis_a159578_R1

private lemma divides (k m : ℕ) (hm : Squarefree m)
    (hb : ∀ p : ℕ, p.Prime → p ∣ m → p < Nat.nth Nat.Prime k) :
    m ∣ primeProduct k := by
  have hk := (primeProduct_pos k).ne'
  rw [← Nat.prod_primeFactors_of_squarefree hm, Nat.prod_primeFactors_dvd_iff hk]
  intro p hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  refine hprime.mem_primeFactors ?_ hk
  have hlt := hb p hprime hdvd
  obtain ⟨i, _, rfl⟩ := Nat.exists_lt_card_nth_eq (p := Nat.Prime) hprime
  have hi := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hlt
  exact Finset.dvd_prod_of_mem (Nat.nth Nat.Prime) (Finset.mem_range.mpr hi)

theorem OMA.solution : OMA.R_oeis_a159578_R1.H2 := by
  intro k _ hm hb
  exact divides k (primeSum k) hm hb
