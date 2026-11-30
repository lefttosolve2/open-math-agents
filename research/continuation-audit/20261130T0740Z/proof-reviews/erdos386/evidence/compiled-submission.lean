import OMAReductions.R_Erdos386_erdos_386_variants_forall_R1

-- The product reconstruction and unboundedness argument follows the merged
-- sibling proofs/Erdos386.erdos_386.R1.H1.lean; the interval-index conversion
-- uses Mathlib's Nat.count and Nat.nth Galois connection.
theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_forall_R1.H1 := by
  intro h k hk
  rw [Nat.frequently_atTop_iff_infinite]
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨n, hn, hsq, a, b, hab⟩ := h k hk (B + 1)
  have hnB : B + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnk : k + 2 ≤ n := le_trans (le_max_right _ _) hn
  have hm : n.choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  let p := Nat.count Nat.Prime a
  let q := Nat.count Nat.Prime (b + 1)
  have hpf : (n.choose k).primeFactors =
      (Finset.Ico p q).image (Nat.nth Nat.Prime) := by
    ext r
    constructor
    · intro hr
      obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
      obtain ⟨ha, hb⟩ := (hab r hrp).mp hrd
      refine Finset.mem_image.mpr ⟨Nat.count Nat.Prime r, ?_, Nat.nth_count hrp⟩
      apply Finset.mem_Ico.mpr
      change Nat.count Nat.Prime a ≤ Nat.count Nat.Prime r ∧
        Nat.count Nat.Prime r < Nat.count Nat.Prime (b + 1)
      constructor
      · apply (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mpr
        simpa only [Nat.nth_count hrp] using ha
      · apply (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr
        rw [Nat.nth_count hrp]
        omega
    · intro hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      have hip : Nat.Prime (Nat.nth Nat.Prime i) :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hi
      have hia : a ≤ Nat.nth Nat.Prime i :=
        (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp hl
      have hib : Nat.nth Nat.Prime i < b + 1 :=
        (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp hu
      exact Nat.mem_primeFactors.mpr ⟨hip, (hab _ hip).mpr ⟨hia, by omega⟩, hm⟩
  have hmem : n ∈ {n : ℕ | k ≤ n - 2 ∧ ∃ p q : ℕ,
      n.choose k = ∏ i ∈ Finset.Ico p q, Nat.nth Nat.Prime i} := by
    refine ⟨by omega, p, q, ?_⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq, hpf,
      Finset.prod_image (fun a _ b _ hab => Nat.nth_injective Nat.infinite_setOfPred_prime hab)]
  have := hB hmem
  omega

example : _root_.OMA.R_Erdos386_erdos_386_variants_forall_R1.H1 := _root_.OMA.solution
#print axioms OMA.solution
