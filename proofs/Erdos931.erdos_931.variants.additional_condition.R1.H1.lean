import OMAReductions.R_Erdos931_erdos_931_variants_additional_condition_R1

/-!
# Proof of `OMA.R_Erdos931_erdos_931_variants_additional_condition_R1.H1`

Shows that a prime `p` belongs to `(∏ i ∈ Finset.Icc 1 k, (n + i)).primeFactors`
iff `p` divides `n + i` for some `i ∈ Finset.Icc 1 k`, hence any pair `(n₁, n₂)`
in the solution set must have `n₁ ≤ N` and `n₂ ≤ 2 * (N + k₁)`, confining the
set to a finite rectangle `Finset.Iic N ×ˢ Finset.Iic (2 * (N + k₁))`.
-/

private lemma mem_primeFactors_prod_Icc_iff {n k p : ℕ} (hp : p.Prime) :
    p ∈ (∏ i ∈ Finset.Icc 1 k, (n + i)).primeFactors ↔
      ∃ i ∈ Finset.Icc 1 k, p ∣ n + i := by
  have hne : (∏ i ∈ Finset.Icc 1 k, (n + i)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    rw [Finset.mem_Icc] at hi
    omega
  rw [Nat.mem_primeFactors, hp.prime.dvd_finsetProd_iff]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨hp, h, hne⟩⟩

theorem OMA.solution : OMA.R_Erdos931_erdos_931_variants_additional_condition_R1.H1 := by
  intro hH2 k₁ k₂ hk₂ hle
  obtain ⟨N, hN⟩ := hH2 k₁ k₂ hk₂ hle
  refine ((Finset.Iic N ×ˢ Finset.Iic (2 * (N + k₁))).finite_toSet).subset ?_
  rintro ⟨n₁, n₂⟩ ⟨h1, h2, hpf⟩
  have hn₁ : n₁ ≤ N := by
    by_contra hgt
    obtain ⟨p, hp, hneq⟩ := hN n₁ n₂ (by omega) h1 h2
    apply hneq
    rw [← mem_primeFactors_prod_Icc_iff hp, ← mem_primeFactors_prod_Icc_iff hp, hpf]
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Iic]
  exact ⟨hn₁, by omega⟩
