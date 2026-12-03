import OMAReductions.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1

-- Step PrimeTuplesConjecture.prime_tuples_conjecture.R1.H2.R1.H1: Dickson-type hypothesis with coprimality implies the version without it

theorem OMA.solution : OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1.H1 := by
  intro hA k hk a b hadm hne
  have hnd : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i : Fin k, ¬ p ∣ ((a i : ℕ) * n + b i) := by
    intro p hp
    obtain ⟨n, hn⟩ := hadm p hp
    refine ⟨n, fun i hi => hn ?_⟩
    exact hi.trans (Finset.dvd_prod_of_mem (fun i => ((a i : ℕ) * n + b i)) (Finset.mem_univ i))
  have hcop : ∀ i : Fin k, Nat.Coprime (a i : ℕ) (b i) := by
    intro i
    by_contra hc
    have hg : Nat.gcd (a i : ℕ) (b i) ≠ 1 := hc
    have hp : (Nat.gcd (a i : ℕ) (b i)).minFac.Prime := Nat.minFac_prime hg
    set p := (Nat.gcd (a i : ℕ) (b i)).minFac with hpdef
    have hpg : p ∣ Nat.gcd (a i : ℕ) (b i) := Nat.minFac_dvd _
    obtain ⟨n, hn⟩ := hnd p hp
    apply hn i
    exact dvd_add (Dvd.dvd.mul_right (hpg.trans (Nat.gcd_dvd_left _ _)) n) (hpg.trans (Nat.gcd_dvd_right _ _))
  have hne' : ∃ i j : Fin k, a i ≠ a j ∨ b i ≠ b j := by
    by_contra h
    push Not at h
    exact hne (fun i j => h i j)
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hprime⟩ := hA hk a b hcop hnd hne' N
  exact ⟨n, hprime, hn⟩
