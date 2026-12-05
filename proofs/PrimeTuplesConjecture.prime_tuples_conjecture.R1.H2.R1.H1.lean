import OMAReductions.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1
import Mathlib

/-!
A prime not dividing the product divides none of its factors, which gives the pointwise
admissibility witness. A common prime factor of `a i` and `b i` would divide the i-th factor for
every `n`, so each form is coprime. Negating the degeneracy hypothesis yields two indices with
different forms, and a set of naturals with elements above every bound is infinite.
-/

theorem OMA.solution :
    OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1.H1 := by
  intro h k hk a b hadm hne
  have hpt : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i : Fin k, ¬ p ∣ ((a i : ℕ) * n + b i) := by
    intro p hp
    obtain ⟨n, hn⟩ := hadm p hp
    exact ⟨n, fun i hi => hn (hi.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))⟩
  have hcop : ∀ i : Fin k, Nat.Coprime (a i : ℕ) (b i) := by
    intro i
    by_contra hc
    obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    obtain ⟨n, hn⟩ := hpt p hp
    exact hn i (dvd_add (Dvd.dvd.mul_right hpa n) hpb)
  have hex : ∃ i j : Fin k, a i ≠ a j ∨ b i ≠ b j := by
    by_contra hc
    apply hne
    intro i j
    by_contra hij
    apply hc
    refine ⟨i, j, ?_⟩
    by_cases h1 : a i = a j
    · right
      exact fun h2 => hij ⟨h1, h2⟩
    · left
      exact h1
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hprime⟩ := h hk a b hcop hpt hex N
  exact ⟨n, hprime, hn⟩
