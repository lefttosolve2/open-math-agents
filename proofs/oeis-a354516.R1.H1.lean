import OMAReductions.R_oeis_a354516_R1

namespace A9S354516
open OMA.S_oeis_a354516

lemma gpf_mem {m : ℕ} (hm : 2 ≤ m) : gpf m ∈ m.primeFactors := by
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup _ hne id
  unfold gpf
  rw [he]
  exact hi

lemma gpf_prime {p : ℕ} (hp : p.Prime) : gpf p = p := by
  unfold gpf
  rw [Nat.Prime.primeFactors hp]
  simp

end A9S354516

theorem OMA.solution : OMA.R_oeis_a354516_R1.H1 := by
  intro k
  split_ifs with hk
  · subst hk
    unfold OMA.S_oeis_a354516.numSol
    rw [Set.encard_eq_top_iff]
    apply Set.Infinite.mono _ Nat.infinite_setOfPred_prime
    intro p hp
    have hp' : p.Prime := hp
    refine ⟨hp'.two_le, ?_⟩
    rw [A9S354516.gpf_prime hp']
    simp
  · unfold OMA.S_oeis_a354516.numSol
    have hset : {m : ℕ | 2 ≤ m ∧ m - OMA.S_oeis_a354516.gpf m = k} =
        (fun p => k + p) '' {p : ℕ | p.Prime ∧ p ∣ k ∧ OMA.S_oeis_a354516.gpf (k + p) = p} := by
      ext m
      simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨hm, hk'⟩
        have hmem := A9S354516.gpf_mem hm
        have hpr := Nat.prime_of_mem_primeFactors hmem
        have hdvd := Nat.dvd_of_mem_primeFactors hmem
        have hle : OMA.S_oeis_a354516.gpf m ≤ m := Nat.le_of_dvd (by omega) hdvd
        have hsum : k + OMA.S_oeis_a354516.gpf m = m := by omega
        refine ⟨OMA.S_oeis_a354516.gpf m, ⟨hpr, ?_, ?_⟩, hsum⟩
        · rw [← hk']
          exact Nat.dvd_sub hdvd (dvd_refl _)
        · rw [hsum]
      · rintro ⟨p, ⟨hp, hpk, hg⟩, rfl⟩
        refine ⟨by have := hp.two_le; omega, ?_⟩
        rw [hg]
        omega
    rw [hset, Function.Injective.encard_image]
    intro a b h
    simpa using h
