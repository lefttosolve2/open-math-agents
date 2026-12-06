import OMAReductions.R_Erdos647_erdos_647_variants_lim_R1_H2_R2

-- Step Erdos647.erdos_647.variants.lim.R1.H2.R2.H1
-- Credit: @torikunn
-- Proves (v_2(m) + 1) * (v_3(m) + 1) * 2^(omega_{>3}(m)) <= tau(m) for all m > 0.

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_lim_R1_H2_R2.H1 := by
  intro m hm
  have hm0 : m ≠ 0 := hm.ne'
  rw [Nat.card_divisors hm0]
  let S := m.primeFactors
  let F := S.filter (fun p => 3 < p)
  let T := S ∪ {2, 3}
  have hprod_eq : (∏ p ∈ S, (m.factorization p + 1)) = ∏ p ∈ T, (m.factorization p + 1) := by
    apply Finset.prod_subset Finset.subset_union_left
    intro p _ hpS
    have h0 : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hpS
    simp [h0]
  have hT_eq : T = insert 2 (insert 3 F) := by
    ext p
    simp only [T, S, F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter]
    constructor
    · rintro (hp | rfl | rfl)
      · have h2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
        by_cases h3 : 3 < p
        · exact Or.inr (Or.inr ⟨hp, h3⟩)
        · have : p = 2 ∨ p = 3 := by omega
          rcases this with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | ⟨hp, _⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl hp
  have h2_not : (2 : ℕ) ∉ insert 3 F := by
    simp [F]
  have h3_not : (3 : ℕ) ∉ F := by
    simp [F]
  have htail : 2 ^ F.card ≤ ∏ p ∈ F, (m.factorization p + 1) := by
    calc
      2 ^ F.card = ∏ _p ∈ F, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ F, (m.factorization p + 1) := by
        apply Finset.prod_le_prod'
        intro p hpF
        have hpS : p ∈ m.primeFactors := (Finset.mem_filter.mp hpF).1
        have hne : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hpS
        omega
  rw [hprod_eq, hT_eq, Finset.prod_insert h2_not, Finset.prod_insert h3_not, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ htail)
