import OMAReductions.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1.H1 := by
  intro h k hk a b hadm hnd
  have hcop : ∀ i : Fin k, Nat.Coprime (a i : ℕ) (b i) := by
    intro i
    by_contra hc
    obtain ⟨p, hp, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    obtain ⟨n, hn⟩ := hadm p hp
    apply hn
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact dvd_add (dvd_mul_of_dvd_left hpd.1 n) hpd.2
  have hpt : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i : Fin k, ¬ p ∣ ((a i : ℕ) * n + b i) := by
    intro p hp
    obtain ⟨n, hn⟩ := hadm p hp
    refine ⟨n, fun i hi => hn ?_⟩
    exact dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hne : ∃ i j : Fin k, a i ≠ a j ∨ b i ≠ b j := by
    by_contra hcon
    push_neg at hcon
    exact hnd hcon
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, hnN, hnp⟩ := h hk a b hcop hpt hne N
  exact ⟨n, hnp, hnN⟩
