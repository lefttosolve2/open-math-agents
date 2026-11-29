import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

open Finset

-- Count complete residue blocks and one terminal block in the ambient interval.
def H1 : Prop :=
  ∀ M T p d : ℕ, 0 < M → p.Prime → 2 < p → p ^ d ≤ T →
    ∃ A : Finset ℕ, A ⊆ range T ∧ A.card * 3 ^ d ≤ 2 * M * T * 2 ^ d ∧
      ∀ t < T, (∀ a < d, 2 * (((M * (t + 1) - 1) / p ^ a) % p) ≤ p) → t ∈ A

-- Exponential decay in the number of digits absorbs the number of bases.
def H2 : Prop :=
  ∀ C : ℕ, ∃ L : ℕ, ∀ T ≥ L, ∃ d : ℕ,
    (Nat.log 2 T) ^ d ≤ T ∧ C * (Nat.log 2 T + 1) * 2 ^ d ≤ 3 ^ d

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  intro count growth M B hM hB
  obtain ⟨L, hL⟩ := growth (2 * M * B)
  refine ⟨L, ?_⟩
  intro T hT
  obtain ⟨d, hd, hs⟩ := hL T hT
  let N := Nat.log 2 T
  let P := (range (N + 1)).filter (fun p => 2 < p ∧ p.Prime)
  have ex (p : ℕ) (hp : p ∈ P) := count M T p d hM (mem_filter.mp hp).2.2 (mem_filter.mp hp).2.1
    ((Nat.pow_le_pow_left (by have := mem_range.mp (mem_filter.mp hp).1; omega : p ≤ N) d).trans hd)
  choose A hA using ex
  let U := P.attach.biUnion (fun p => A p.val p.property)
  refine ⟨U, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp ht
    exact (hA p.val p.property).1 hp
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < B)).2
    apply Nat.le_of_mul_le_mul_right (c := 3 ^ d) _ (by positivity)
    have hc : U.card ≤ ∑ p ∈ P.attach, (A p.val p.property).card := card_biUnion_le
    have hn : P.card ≤ N + 1 := (card_le_card (filter_subset _ _)).trans (by simp)
    calc
      U.card * B * 3 ^ d = (U.card * 3 ^ d) * B := by ring
      _ ≤ ((∑ p ∈ P.attach, (A p.val p.property).card) * 3 ^ d) * B := by gcongr
      _ = (∑ p ∈ P.attach, (A p.val p.property).card * 3 ^ d) * B := by rw [sum_mul]
      _ ≤ (∑ _p ∈ P.attach, 2 * M * T * 2 ^ d) * B := by
        exact Nat.mul_le_mul_right _ (sum_le_sum fun p _ => (hA p.val p.property).2.1)
      _ = P.card * (2 * M * T * 2 ^ d) * B := by simp
      _ ≤ (N + 1) * (2 * M * T * 2 ^ d) * B := by gcongr
      _ = T * (2 * M * B * (N + 1) * 2 ^ d) := by ring
      _ ≤ T * 3 ^ d := Nat.mul_le_mul_left _ hs
  · intro t ht p hp hp2 hpn hall
    have hmem : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpn), hp2, hp⟩
    exact mem_biUnion.mpr ⟨⟨p, hmem⟩, mem_attach _ _, (hA p hmem).2.2 t ht (fun a _ => hall a)⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1
