import OMAReductions.R_Erdos396_erdos_396_R10_H2_R1_H3_R1_H2_R2

/-! Counting blocks after discarding deficient repeated prime powers. -/

namespace OMA.R_Erdos396_erdos_396_R10_H2_R1_H3_R1_H2_R2_H1_R1

-- A positive upper density of block starts with at least one carry per prime.
def H1 : Prop := by
  classical
  exact
    ∀ w : ℕ, ∃ d : ℕ, ∀ L : ℕ, ∃ N ≥ L,
    N < d * ((Finset.range N).filter (fun b =>
      ∀ m ∈ Finset.Icc b (b + w), ∀ p ∈ m.primeFactors,
        ∃ j ∈ Finset.Icc 1 (2 * m), p ^ j ≤ 2 * (m % p ^ j))).card

-- Blocks meeting a deficient repeated prime power have density zero.
def H2 : Prop := by
  classical
  exact
    ∀ w d : ℕ, ∃ L : ℕ, ∀ N ≥ L,
    d * ((Finset.range N).filter (fun b =>
      ∃ m ∈ Finset.Icc b (b + w), ∃ p ∈ m.primeFactors,
        2 ≤ m.factorization p ∧
        m.centralBinom.factorization p < m.factorization p)).card ≤ N

-- A carry on doubling gives divisibility by its base prime.
def H3 : Prop :=
  ∀ m p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (m % p ^ j) →
    1 ≤ m.centralBinom.factorization p

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R10_H2_R1_H3_R1_H2_R2.H1 := by
  classical
  intro blocks exceptional carry w B
  obtain ⟨d, hd⟩ := blocks w
  obtain ⟨L, hL⟩ := exceptional w (2 * d)
  obtain ⟨N, hN, hgood⟩ := hd (max L (2 * d * (B + 1)))
  have hbad := hL N (le_trans (le_max_left _ _) hN)
  let good : Finset ℕ := (Finset.range N).filter (fun b =>
    ∀ m ∈ Finset.Icc b (b + w), ∀ p ∈ m.primeFactors,
      ∃ j ∈ Finset.Icc 1 (2 * m), p ^ j ≤ 2 * (m % p ^ j))
  let bad : Finset ℕ := (Finset.range N).filter (fun b =>
    ∃ m ∈ Finset.Icc b (b + w), ∃ p ∈ m.primeFactors,
      2 ≤ m.factorization p ∧ m.centralBinom.factorization p < m.factorization p)
  change N < d * good.card at hgood
  change 2 * d * bad.card ≤ N at hbad
  have hsize : 2 * d * (B + 1) ≤ N := le_trans (le_max_right _ _) hN
  have hex : ∃ b ∈ good, b ∉ bad ∪ Finset.range (B + 1) := by
    by_contra! h
    have hc := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at hc
    have hh := Nat.mul_le_mul_left (2 * d) hc
    rw [Nat.mul_add, Nat.mul_assoc] at hh
    omega
  obtain ⟨b, hg, h⟩ := hex
  rw [Finset.mem_union, not_or, Finset.mem_range] at h
  simp only [good, Finset.mem_filter] at hg
  obtain ⟨hbN, hg⟩ := hg
  refine ⟨b, by omega, ?_⟩
  intro m hm
  have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  apply (Nat.factorization_le_iff_dvd hm0 (Nat.centralBinom_pos _).ne').1
  intro p
  by_contra! hf
  have hp : p ∈ m.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  obtain ⟨j, hj, hc⟩ := hg m hm p hp
  have hone := carry m p j (Nat.prime_of_mem_primeFactors hp) (Finset.mem_Icc.mp hj).1 hc
  exact h.1 (Finset.mem_filter.mpr ⟨hbN, m, hm, p, hp, by omega, hf⟩)

end OMA.R_Erdos396_erdos_396_R10_H2_R1_H3_R1_H2_R2_H1_R1
