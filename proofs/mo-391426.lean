import OMAStatements.S_mo_391426
import Mathlib

/-!
For a set `S` with `k` elements, the image of `S` under a projection has `k` elements exactly when
the projection is injective on `S`. The number of `k`-subsets of `E` is `C(|E|, k)`, and
`C(|E|, k) ≤ |E|^k ≤ (n²)^k`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_391426.main := by
  intro n k E
  refine ⟨fun S => ?_, Finset.card_powersetCard k E, ?_⟩
  · unfold OMA.S_mo_391426.enumerate
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hS, hk⟩, h1, h2⟩
      refine ⟨hS, hk, ?_, ?_⟩
      · rw [← hk] at h1
        exact Finset.card_image_iff.mp h1
      · rw [← hk] at h2
        exact Finset.card_image_iff.mp h2
    · rintro ⟨hS, hk, h1, h2⟩
      refine ⟨⟨hS, hk⟩, ?_, ?_⟩
      · rw [Finset.card_image_iff.mpr h1, hk]
      · rw [Finset.card_image_iff.mpr h2, hk]
  · rw [Finset.card_powersetCard]
    have hE : E.card ≤ n * n := by
      have h := Finset.card_le_univ E
      rwa [Fintype.card_prod, Fintype.card_fin] at h
    have e : (n * n) ^ k = n ^ (2 * k) := by
      rw [← pow_two, ← pow_mul]
    rw [← e]
    exact (Nat.choose_le_pow E.card k).trans (Nat.pow_le_pow_left hE k)
