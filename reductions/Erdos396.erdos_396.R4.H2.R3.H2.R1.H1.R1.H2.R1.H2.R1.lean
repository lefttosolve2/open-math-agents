import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1_H2_R1

/-! Count failed carry tests on blocks of smooth consecutive integers. -/
namespace OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- Simultaneous smoothness of the shifts at any fixed power scale. -/
def H1 : Prop := ∀ L j : ℕ, ∃ D : ℕ, ∀ A : ℕ, ∃ N ≥ A,
    let B := (range N).filter fun n => L ≤ n ∧ ∀ i < L, ∀ p : ℕ,
      p.Prime → p ∣ n - i → p ^ j ≤ N
    N < D * B.card

/-- On sufficiently smooth blocks, the first moment of the number of
failed shift-prime tests is at most one half per block. -/
def H2 : Prop := ∀ L : ℕ, ∃ j ≥ 2, ∀ k ≥ 1, ∃ M : ℕ, ∀ N ≥ M,
    let B := (range N).filter fun n => L ≤ n ∧ ∀ i < L, ∀ p : ℕ,
      p.Prime → p ∣ n - i → p ^ j ≤ N
    2 * (∑ n ∈ B, ∑ i ∈ range L, ((n-i).primeFactors.filter fun p =>
      N < p ^ k ∧ ∀ t : ℕ, 2 * (((n-i) / p) % p ^ t) < p ^ t).card) ≤ B.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1_H2_R1.H2 := by
  intro density moment L
  obtain ⟨j, _, hj⟩ := moment L
  obtain ⟨D, hD⟩ := density L j
  refine ⟨2 * D, fun k hk A => ?_⟩
  obtain ⟨M, hM⟩ := hj k hk
  obtain ⟨N, hN, hsize⟩ := hD (max A M)
  let B := (range N).filter fun n => L ≤ n ∧ ∀ i < L, ∀ p : ℕ,
    p.Prime → p ∣ n - i → p ^ j ≤ N
  let F := fun (n i : ℕ) => (n-i).primeFactors.filter fun p =>
    N < p ^ k ∧ ∀ t : ℕ, 2 * (((n-i) / p) % p ^ t) < p ^ t
  let w := fun n => ∑ i ∈ range L, (F n i).card
  let E := B.filter fun n => 0 < w n
  have hm : 2 * (∑ n ∈ B, w n) ≤ B.card := hM N ((le_max_right ..).trans hN)
  have he : E.card ≤ ∑ n ∈ B, w n := calc
    E.card = ∑ n ∈ E, 1 := by simp
    _ ≤ ∑ n ∈ E, w n := sum_le_sum fun n hn => (mem_filter.mp hn).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; omega)
  change N < D * B.card at hsize
  refine ⟨N, (le_max_left ..).trans hN, B \ E, ?_, ?_⟩
  · have hc := card_le_card_sdiff_add_card (s := B) (t := E)
    have hb : B.card ≤ 2 * (B \ E).card := by omega
    have bound := Nat.mul_le_mul_left D hb
    exact hsize.trans_le (by simpa [mul_left_comm, mul_assoc, mul_comm] using bound)
  · intro n hn
    obtain ⟨hb, hout⟩ := mem_sdiff.mp hn
    obtain ⟨hr, hl, _⟩ := mem_filter.mp hb
    refine ⟨hl, mem_range.mp hr, fun i hi p hp hpk hd => ?_⟩
    by_contra! h
    have hmem : p ∈ F n i := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩, hpk, h⟩
    have hw : (F n i).card ≤ w n :=
      single_le_sum (f := fun a => (F n a).card) (by intros; omega) (mem_range.mpr hi)
    exact hout (mem_filter.mpr ⟨hb, (card_pos.mpr ⟨p, hmem⟩).trans_le hw⟩)

end OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1_H2_R1_H2_R1
