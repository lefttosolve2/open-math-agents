import OMAReductions.R_oeis_a087200_R2

/-!
Proof using infinitude of primes and the least-element
property of nonempty subsets of the natural numbers.

Credit: @AlexZander-666
License: Apache-2.0
-/

private theorem prime_offset_above (P B : ℕ) :
    ∃ m : ℕ, B < m ∧ (P + m).Prime := by
  obtain ⟨q, hq, hp⟩ :=
    Nat.exists_infinite_primes (P + B + 1)
  refine ⟨q - P, ?_, ?_⟩
  · omega
  · have heq : P + (q - P) = q := by
      omega
    rwa [heq]

theorem OMA.solution : OMA.R_oeis_a087200_R2.H1 := by
  intro n hn
  have hex :=
    prime_offset_above
      (OMA.S_oeis_a087200.primorial n) 1
  have hne :
      ({m : ℕ |
        1 < m ∧
          (OMA.S_oeis_a087200.primorial n + m).Prime}).Nonempty :=
    hex
  have hmem := Nat.sInf_mem hne
  have hfirst : 1 < OMA.S_oeis_a087200.firstM n := by
    unfold OMA.S_oeis_a087200.firstM
    first
    | exact hmem.1
    | have hne' :
          ({m : ℕ |
            (OMA.S_oeis_a087200.primorial n + m).Prime ∧
              1 < m}).Nonempty := by
        obtain ⟨m, hm, hp⟩ := hex
        exact ⟨m, hp, hm⟩
      exact (Nat.sInf_mem hne').2
    | have hne' :
          ({m : ℕ |
            2 ≤ m ∧
              (OMA.S_oeis_a087200.primorial n + m).Prime}).Nonempty := by
        obtain ⟨m, hm, hp⟩ := hex
        exact ⟨m, by omega, hp⟩
      have hmem' := Nat.sInf_mem hne'
      exact Nat.lt_of_succ_le hmem'.1
    | have hne' :
          ({m : ℕ |
            (OMA.S_oeis_a087200.primorial n + m).Prime ∧
              2 ≤ m}).Nonempty := by
        obtain ⟨m, hm, hp⟩ := hex
        exact ⟨m, hp, by omega⟩
      have hmem' := Nat.sInf_mem hne'
      exact Nat.lt_of_succ_le hmem'.2
  exact ⟨hfirst,
    prime_offset_above
      (OMA.S_oeis_a087200.primorial n)
      (OMA.S_oeis_a087200.firstM n)⟩
