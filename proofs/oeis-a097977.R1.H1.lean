import OMAReductions.R_oeis_a097977_R1

-- Step oeis-a097977.R1.H1: hypothesis H1 of reduction oeis-a097977.R1
-- Credit: @joe-salamy-2
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ∃ p : ℕ, p.Prime ∧ Squarefree (p + n) ∧ (p + n).primeFactors.card = n

lemma a097977_squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hpa : Nat.Prime a := hs a (Finset.mem_insert_self a s)
    have hps : ∀ p ∈ s, Nat.Prime p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      rw [Nat.coprime_prod_right_iff]
      intro p hp
      exact (Nat.coprime_primes hpa (hps p hp)).mpr (fun h => ha (h ▸ hp))
    rw [Nat.squarefree_mul hcop]
    exact ⟨Prime.squarefree (Nat.prime_iff.mp hpa), ih hps⟩

lemma a097977_primeFactors_prod_card {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, p).primeFactors.card = s.card := by
  rw [Nat.primeFactors_prod hs]

theorem OMA.solution : OMA.R_oeis_a097977_R1.H1 := by
  intro n hn1 hn6
  interval_cases n
  · refine ⟨2, by norm_num, ?_, ?_⟩
    · rw [show (2:ℕ) + 1 = 3 by norm_num, show (3:ℕ) = ∏ p ∈ ({3} : Finset ℕ), p by decide]
      exact a097977_squarefree_prod_primes (by decide)
    · rw [show (2:ℕ) + 1 = 3 by norm_num, show (3:ℕ) = ∏ p ∈ ({3} : Finset ℕ), p by decide]
      exact a097977_primeFactors_prod_card (by decide)
  · refine ⟨13, by norm_num, ?_, ?_⟩
    · rw [show (13:ℕ) + 2 = 15 by norm_num, show (15:ℕ) = ∏ p ∈ ({3,5} : Finset ℕ), p by decide]
      exact a097977_squarefree_prod_primes (by decide)
    · rw [show (13:ℕ) + 2 = 15 by norm_num, show (15:ℕ) = ∏ p ∈ ({3,5} : Finset ℕ), p by decide]
      exact a097977_primeFactors_prod_card (by decide)
  · refine ⟨67, by norm_num, ?_, ?_⟩
    · rw [show (67:ℕ) + 3 = 70 by norm_num, show (70:ℕ) = ∏ p ∈ ({2,5,7} : Finset ℕ), p by decide]
      exact a097977_squarefree_prod_primes (by decide)
    · rw [show (67:ℕ) + 3 = 70 by norm_num, show (70:ℕ) = ∏ p ∈ ({2,5,7} : Finset ℕ), p by decide]
      exact a097977_primeFactors_prod_card (by decide)
  · refine ⟨1151, by norm_num, ?_, ?_⟩
    · rw [show (1151:ℕ) + 4 = 1155 by norm_num, show (1155:ℕ) = ∏ p ∈ ({3,5,7,11} : Finset ℕ), p by decide]
      exact a097977_squarefree_prod_primes (by decide)
    · rw [show (1151:ℕ) + 4 = 1155 by norm_num, show (1155:ℕ) = ∏ p ∈ ({3,5,7,11} : Finset ℕ), p by decide]
      exact a097977_primeFactors_prod_card (by decide)
  · refine ⟨9277, by norm_num, ?_, ?_⟩
    · rw [show (9277:ℕ) + 5 = 9282 by norm_num, show (9282:ℕ) = ∏ p ∈ ({2,3,7,13,17} : Finset ℕ), p by decide]
      exact a097977_squarefree_prod_primes (by decide)
    · rw [show (9277:ℕ) + 5 = 9282 by norm_num, show (9282:ℕ) = ∏ p ∈ ({2,3,7,13,17} : Finset ℕ), p by decide]
      exact a097977_primeFactors_prod_card (by decide)
  · refine ⟨1616609, by norm_num, ?_, ?_⟩
    · rw [show (1616609:ℕ) + 6 = 1616615 by norm_num, show (1616615:ℕ) = ∏ p ∈ ({5,7,11,13,17,19} : Finset ℕ), p by decide]
      exact a097977_squarefree_prod_primes (by decide)
    · rw [show (1616609:ℕ) + 6 = 1616615 by norm_num, show (1616615:ℕ) = ∏ p ∈ ({5,7,11,13,17,19} : Finset ℕ), p by decide]
      exact a097977_primeFactors_prod_card (by decide)
