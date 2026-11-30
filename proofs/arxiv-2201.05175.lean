import OMAStatements.S_arxiv_2201_05175
import Mathlib

open OMA.S_arxiv_2201_05175

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_05175.main := by
  intro σ n j hS hA i
  have hni := hS i
  have hn1 := hS (i + 1)
  have hji := hA i
  have hjprev := hA (i - 1)
  have hjnext := hA (i + 1)
  have hsub_add : i - 1 + 1 = i := sub_add_cancel i 1
  rw [hsub_add] at hjprev
  have h0_le : ∀ k : ℤ, 0 ≤ update n j k := by
    intro k
    have hSk := hS k
    have hAk := hA k
    have hAkm := hA (k - 1)
    rw [sub_add_cancel] at hAkm
    dsimp only [update]
    by_cases hk : n k ≤ 1
    · have h1 := hAk.2.1 hk
      have h2 := hAkm.2.2 hk
      omega
    · rcases hAk.1 with h1 | h1 <;> rcases hAkm.1 with h2 | h2 <;> omega
  refine ⟨h0_le i, ?_, ?_⟩
  · dsimp only [update]
    rw [show i + 1 - 1 = i by ring]
    by_cases hi1 : n i ≤ 1
    · left
      have h1 := hji.2.1 hi1
      have h2 := hjprev.2.2 hi1
      omega
    · by_cases hi2 : n (i + 1) ≤ 1
      · right
        have h1 := hjnext.2.1 hi2
        have h2 := hji.2.2 hi2
        omega
      · rcases hji.1 with hji_eq | hji_eq
        · right
          rcases hjnext.1 with h2 | h2 <;> omega
        · left
          rcases hjprev.1 with h2 | h2 <;> omega
  · dsimp only [update]
    have heven : ((j (i - 1) - j i : ℤ) : ZMod 2) = 0 := by
      rcases hjprev.1 with h1 | h1 <;> rcases hji.1 with h2 | h2 <;>
      · rw [h1, h2]; decide
    have hcast : ((n i + j (i - 1) - j i : ℤ) : ZMod 2) =
        (n i : ZMod 2) + ((j (i - 1) - j i : ℤ) : ZMod 2) := by push_cast; ring
    rw [hcast, heven, add_zero, hni.2.2]
