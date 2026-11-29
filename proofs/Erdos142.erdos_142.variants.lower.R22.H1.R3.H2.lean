import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R3
import Mathlib

/-! Subadditivity `r k (4 * N) ≤ 4 * r k N` by partitioning `Icc 1 (4 * N)` into four blocks. -/

open Erdos142 Finset

private lemma shift_block_le {k N j : ℕ} {S : Finset ℕ}
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    (S.filter (fun x => j * N < x ∧ x ≤ (j + 1) * N)).card ≤ r k N := by
  let B := S.filter (fun x => j * N < x ∧ x ≤ (j + 1) * N)
  let T := B.image (fun x => x - j * N)
  have hTcard : T.card = B.card := by
    refine Finset.card_image_of_injOn ?_
    intro x hx y hy hxy
    simp only [B, Finset.mem_coe, Finset.mem_filter] at hx hy
    dsimp only at hxy
    omega
  have hTsub : T ⊆ Finset.Icc 1 N := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simp only [B, Finset.mem_filter] at hx
    have hmul : (j + 1) * N = j * N + N := by ring
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hTfree : (T : Set ℕ).IsAPOfLengthFree k := by
    intro P hPT hAP
    rcases hAP with ⟨a, d, hlen, hP⟩
    let P' : Set ℕ := (fun x => x + j * N) '' P
    have hinj : Function.Injective (fun x => x + j * N) := add_left_injective (j * N)
    have hP'sub : P' ⊆ (S : Set ℕ) := by
      rintro y ⟨x, hxP, rfl⟩
      have hxT : x ∈ T := hPT hxP
      rcases Finset.mem_image.mp hxT with ⟨z, hzB, hzx⟩
      simp only [B, Finset.mem_filter] at hzB
      have hzy : x + j * N = z := by omega
      dsimp only
      rw [hzy]
      exact hzB.1
    have hP'card : ENat.card ↑P' = ENat.card ↑P :=
      ENat.card_congr (Equiv.Set.image (fun x => x + j * N) P hinj).symm
    have hP'AP : P'.IsAPOfLength k := by
      refine ⟨a + j * N, d, ?_, ?_⟩
      · simpa [hP'card] using hlen
      · ext y
        simp only [P', Set.mem_image, hP, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
          exact ⟨i, hi, by simp only [nsmul_eq_mul]; ring⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨a + i • d, ⟨i, hi, rfl⟩, by simp only [nsmul_eq_mul]; ring⟩
    have hres := hfree P' hP'sub hP'AP
    simpa [hP'card] using hres
  rw [← hTcard]
  exact OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3.card_le_maxCard hTsub hTfree

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3.H2 := by
  intro k N _
  change Set.IsAPOfLengthFree.maxCard k (4 * N) ≤ 4 * r k N
  rw [Set.IsAPOfLengthFree.maxCard]
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  let B0 := S.filter (fun x => 0 * N < x ∧ x ≤ 1 * N)
  let B1 := S.filter (fun x => 1 * N < x ∧ x ≤ 2 * N)
  let B2 := S.filter (fun x => 2 * N < x ∧ x ≤ 3 * N)
  let B3 := S.filter (fun x => 3 * N < x ∧ x ≤ 4 * N)
  have hcov : S ⊆ B0 ∪ B1 ∪ B2 ∪ B3 := by
    intro x hx
    have hxIcc := Finset.mem_Icc.mp (hS hx)
    simp only [B0, B1, B2, B3, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : x ≤ N
    · left; left; left; exact ⟨hx, by omega, by omega⟩
    · by_cases h2 : x ≤ 2 * N
      · left; left; right; exact ⟨hx, by omega, by omega⟩
      · by_cases h3 : x ≤ 3 * N
        · left; right; exact ⟨hx, by omega, by omega⟩
        · right; exact ⟨hx, by omega, by omega⟩
  have hcard : S.card ≤ B0.card + B1.card + B2.card + B3.card := by
    calc S.card ≤ (B0 ∪ B1 ∪ B2 ∪ B3).card := Finset.card_le_card hcov
      _ ≤ (B0 ∪ B1 ∪ B2).card + B3.card := Finset.card_union_le _ _
      _ ≤ (B0 ∪ B1).card + B2.card + B3.card := by linarith [Finset.card_union_le (B0 ∪ B1) B2]
      _ ≤ B0.card + B1.card + B2.card + B3.card := by linarith [Finset.card_union_le B0 B1]
  have h0 : B0.card ≤ r k N := shift_block_le (j := 0) hfree
  have h1 : B1.card ≤ r k N := shift_block_le (j := 1) hfree
  have h2 : B2.card ≤ r k N := shift_block_le (j := 2) hfree
  have h3 : B3.card ≤ r k N := shift_block_le (j := 3) hfree
  omega
