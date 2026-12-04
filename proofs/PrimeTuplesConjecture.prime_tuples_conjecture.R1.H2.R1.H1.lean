import OMAReductions.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1

-- Step PrimeTuplesConjecture.prime_tuples_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction PrimeTuplesConjecture.prime_tuples_conjecture.R1.H2.R1
-- Credit: @brennanmceachran
-- H1 := (∀ {k : ℕ}, 2 ≤ k → ∀ (a : Fin k → ℕ+) (b : Fin k → ℕ),     (∀ i : Fin k, Nat.Coprime (a i : ℕ) (b i)) →     (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i : Fin k, ¬ p ∣ ((a i : ℕ) * n + b i)) →     (∃ i j : Fin k, a i ≠ a j ∨ b i ≠ b j) →     ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ i : Fin k, ((a i : ℕ) * n + b i).Prime) →   (∀ {k : ℕ}, 2 ≤ k → ∀ (a : Fin k → ℕ+) (b : Fin k → ℕ),     (∀ p : ℕ, p.Prime → ∃ n, ¬ p ∣ ∏ i, (a i * n + b i)) →     ¬ (∀ i j, a i = a j ∧ b i = b j) →     Set.Infinite {n : ℕ | ∀ i : Fin k, (a i * n + b i).Prime})

theorem OMA.solution : OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1.H1 := by
  classical
  intro h k hk a b hadm hvar
  have hpoint (p : ℕ) (hp : p.Prime) :
      ∃ n : ℕ, ∀ i, ¬ p ∣ ((a i : ℕ) * n + b i) := by
    obtain ⟨n, hn⟩ := hadm p hp
    refine ⟨n, fun i hi => hn (hi.trans ?_)⟩
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hcop (i : Fin k) : Nat.Coprime (a i : ℕ) (b i) := by
    by_contra hn
    obtain ⟨p, hp, ha, hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    obtain ⟨n, havoid⟩ := hpoint p hp
    exact havoid i (dvd_add (dvd_mul_of_dvd_left ha n) hb)
  have hd : ∃ i j, a i ≠ a j ∨ b i ≠ b j := by
    by_contra! heq
    exact hvar heq
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hall⟩ := h hk a b hcop hpoint hd N
  exact ⟨n, hall, hn⟩

