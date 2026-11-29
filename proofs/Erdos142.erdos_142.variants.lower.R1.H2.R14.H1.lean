import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14
import Mathlib

namespace OMA.Blocks
open Finset

theorem free_shift {S U : Set ℕ} {l : ℕ∞} (c : ℕ) (hS : S.IsAPOfLengthFree l)
    (hU : (fun x => x + c) '' U ⊆ S) : U.IsAPOfLengthFree l := by
  intro V hV hAP
  obtain ⟨a, d, hcard, hVeq⟩ := hAP
  apply hS ((fun x => x + c) '' V) ((Set.image_mono hV).trans hU)
  refine ⟨a + c, d, ?_, ?_⟩
  · rw [ENat.card_image_of_injective _ _ (add_left_injective c)]
    exact hcard
  · rw [hVeq]
    ext y
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, by ring⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨a + n • d, ⟨n, hn, rfl⟩, by ring⟩

theorem empty_free (l : ℕ∞) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree l := by
  intro T hT hAP
  obtain ⟨a, d, hcard, -⟩ := hAP
  have he : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
  rw [he] at hcard
  have h0 : (0 : ℕ∞) = l := by simpa using hcard
  rw [← h0]
  exact zero_le_one

theorem block_bound (k M N : ℕ) (hM : 0 < M) :
    Set.IsAPOfLengthFree.maxCard k N ≤ ((N + M - 1) / M) * Set.IsAPOfLengthFree.maxCard k M := by
  classical
  have hbdd : ∀ n : ℕ, BddAbove {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 n)
      (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
    intro n
    refine ⟨n, ?_⟩
    rintro _ ⟨U, hU, -, rfl⟩
    simpa using Finset.card_le_card hU
  obtain ⟨S, hSsub, hSfree, hScard⟩ := Nat.sSup_mem (s := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree k)}) ⟨0, ∅, Finset.empty_subset _, empty_free k, rfl⟩ (hbdd N)
  have hr : Set.IsAPOfLengthFree.maxCard k N = S.card := hScard.symm
  rw [hr]
  set q := (N + M - 1) / M with hq
  have hmaps : ∀ x ∈ S, (x - 1) / M ∈ range q := by
    intro x hx
    have hxN := mem_Icc.mp (hSsub hx)
    rw [mem_range, hq]
    have h1 : (x - 1) / M ≤ (N - 1) / M := Nat.div_le_div_right (by omega)
    have h2 : (N - 1) / M + 1 = (N - 1 + M) / M := (Nat.add_div_right _ hM).symm
    have h3 : N - 1 + M = N + M - 1 := by omega
    rw [h3] at h2
    omega
  rw [card_eq_sum_card_fiberwise hmaps]
  have hblock : ∀ j ∈ range q, (S.filter (fun x => (x - 1) / M = j)).card ≤
      Set.IsAPOfLengthFree.maxCard k M := by
    intro j _
    set B := S.filter (fun x => (x - 1) / M = j) with hB
    have hBprop : ∀ x ∈ B, x ∈ S ∧ M * j + 1 ≤ x ∧ x ≤ M * j + M := by
      intro x hx
      obtain ⟨hxS, hxj⟩ := mem_filter.mp hx
      have hxN := mem_Icc.mp (hSsub hxS)
      have h1 := Nat.div_add_mod (x - 1) M
      have h2 := Nat.mod_lt (x - 1) hM
      rw [hxj] at h1
      exact ⟨hxS, by omega, by omega⟩
    set B' := B.image (fun x => x - M * j) with hB'
    have hcard : B'.card = B.card := by
      refine card_image_of_injOn ?_
      intro x hx y hy hxy
      have := (hBprop x hx).2.1
      have := (hBprop y hy).2.1
      simp only at hxy
      omega
    rw [← hcard]
    unfold Set.IsAPOfLengthFree.maxCard
    refine le_csSup (hbdd M) ⟨B', ?_, ?_, rfl⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have := hBprop x hx
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · apply free_shift (M * j) hSfree
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_coe.mp hy)
      have := hBprop x hx
      have e : x - M * j + M * j = x := by omega
      simp only [e]
      exact mem_coe.mpr this.1
  calc ∑ j ∈ range q, (S.filter (fun x => (x - 1) / M = j)).card
      ≤ ∑ _j ∈ range q, Set.IsAPOfLengthFree.maxCard k M := sum_le_sum hblock
    _ = q * Set.IsAPOfLengthFree.maxCard k M := by rw [sum_const, card_range, smul_eq_mul]

end OMA.Blocks

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14.H1 := by
  intro k M N hMN
  change Set.IsAPOfLengthFree.maxCard k N * M ≤ 2 * (Set.IsAPOfLengthFree.maxCard k M * N)
  rcases Nat.eq_zero_or_pos M with h0 | hM
  · subst h0; simp
  have h1 := OMA.Blocks.block_bound k M N hM
  have h2 : (N + M - 1) / M * M ≤ N + M - 1 := Nat.div_mul_le_self _ _
  have h3 : (N + M - 1) / M * M ≤ 2 * N := by omega
  calc Set.IsAPOfLengthFree.maxCard k N * M
      ≤ ((N + M - 1) / M) * Set.IsAPOfLengthFree.maxCard k M * M := Nat.mul_le_mul_right _ h1
    _ = ((N + M - 1) / M * M) * Set.IsAPOfLengthFree.maxCard k M := by ring
    _ ≤ (2 * N) * Set.IsAPOfLengthFree.maxCard k M := Nat.mul_le_mul_right _ h3
    _ = 2 * (Set.IsAPOfLengthFree.maxCard k M * N) := by ring
