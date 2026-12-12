import OMAReductions.R_Erdos291_erdos_291_parts_i_R1

namespace OMA.R_Erdos291_erdos_291_parts_i_R1_H2_R1

-- Above the square root, digit classes are ordinary quotient intervals.
def H1 : Prop :=
  ∀ n p d : ℕ, p.Prime → p ≤ n → n < p * p →
    (n / p ^ Nat.log p n = d ↔ d * p ≤ n ∧ n < (d + 1) * p)

-- Retain at least sqrt x candidates after sieving the smaller primes.
def H2 : Prop :=
  ∀ X : ℕ, ∃ x : ℕ, X ≤ x ∧
  let S := (Finset.Icc x (2 * x)).filter fun n =>
    ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p * p ≤ n →
      let d := n / p ^ Nat.log p n
      ¬ (p ∣ ∑ j ∈ Finset.Icc 1 d, d.factorial / j)
  x ≤ S.card ^ 2

-- Count large-prime obstructions with multiplicity, allowing a sparse-block error.
def H3 : Prop :=
  ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
  let S := (Finset.Icc x (2 * x)).filter fun n =>
    ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p * p ≤ n →
      let d := n / p ^ Nat.log p n
      ¬ (p ∣ ∑ j ∈ Finset.Icc 1 d, d.factorial / j)
  10 * (∑ p ∈ (Finset.Icc 2 (2 * x)).filter Nat.Prime,
    (S.filter fun n => p ≤ n ∧ n < p * p ∧
      let d := n / p
      p ∣ ∑ j ∈ Finset.Icc 1 d, d.factorial / j).card) ≤
    8 * S.card + Nat.sqrt x

lemma quotient_intervals : H1 := by
  intro n p d hp hpn hn
  rw [Nat.log_eq_one_iff'.mpr ⟨hpn, hn⟩, pow_one,
    ← Nat.le_div_iff_mul_le hp.pos, ← Nat.div_lt_iff_lt_mul hp.pos]
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos291_erdos_291_parts_i_R1.H2 := by
  intro h1 h2 h3 N
  obtain ⟨X, hx⟩ := h3
  obtain ⟨x, hxx, hs⟩ := h2 (max X (max N 1))
  have hx' := hx x (by omega)
  let S := (Finset.Icc x (2 * x)).filter fun n =>
    ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p * p ≤ n →
      let d := n / p ^ Nat.log p n
      ¬ (p ∣ ∑ j ∈ Finset.Icc 1 d, d.factorial / j)
  let P := (Finset.Icc 2 (2 * x)).filter Nat.Prime
  let B := fun p : ℕ => S.filter fun n => p ≤ n ∧ n < p * p ∧
    let d := n / p
    p ∣ ∑ j ∈ Finset.Icc 1 d, d.factorial / j
  change x ≤ S.card ^ 2 at hs
  change 10 * (∑ p ∈ P, (B p).card) ≤ 8 * S.card + Nat.sqrt x at hx'
  have hr : Nat.sqrt x ≤ S.card := by
    exact (Nat.sqrt_le_sqrt hs).trans (by simp)
  have hpos : 0 < S.card := by
    by_contra! h
    rw [show S.card = 0 by omega] at hs
    simp at hs
    omega
  have hu : (P.biUnion B).card < S.card :=
    lt_of_le_of_lt Finset.card_biUnion_le (by omega)
  obtain ⟨n, hn, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
  obtain ⟨hnx, hsmall⟩ := Finset.mem_filter.mp hn
  obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hnx
  refine ⟨n, by omega, by omega, ?_⟩
  intro p hp hpn
  by_cases h : p * p ≤ n
  · exact hsmall p (Finset.mem_Icc.mpr ⟨hp.two_le, hpn⟩) hp h
  have he : n / p ^ Nat.log p n = n / p :=
    (h1 n p (n / p) hp hpn (by omega)).mpr
      ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self _)⟩
  dsimp only
  rw [he]
  intro hb
  apply hout
  exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpn.trans hh⟩, hp⟩,
    Finset.mem_filter.mpr ⟨hn, hpn, by omega, hb⟩⟩

end OMA.R_Erdos291_erdos_291_parts_i_R1_H2_R1
