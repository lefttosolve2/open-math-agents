import OMAStatements.S_arxiv_2506_19675
import Mathlib

-- Theorem 1.4 (i) and equation (4.1) of arXiv:2506.19675. Direct count in S_4: there are 10
-- elements with x^2 = 1, so b_2 = 5, and |L_k| ≤ 5 k for every k (checked for k ≤ 4, and
-- |L_k| ≤ 24 < 5 k beyond). Then 24 ≤ 5 * 6.

open OMA.S_arxiv_2506_19675 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_19675.main := by
  have hcard : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Fintype.card_perm]; rfl
  have h2 : (frobeniusSet (Equiv.Perm (Fin 4)) 2).card = 10 := by decide
  have h1 : (frobeniusSet (Equiv.Perm (Fin 4)) 1).card ≤ 5 := by decide
  have h3 : (frobeniusSet (Equiv.Perm (Fin 4)) 3).card ≤ 15 := by decide +kernel
  have h4 : (frobeniusSet (Equiv.Perm (Fin 4)) 4).card ≤ 20 := by decide +kernel
  have hsmall : ∀ k : ℕ, k ≤ 4 → 0 < k → (frobeniusSet (Equiv.Perm (Fin 4)) k).card ≤ 5 * k := by
    intro k hk hk0
    interval_cases k
    · exact h1
    · rw [h2]
    · exact h3
    · exact h4
  have hB : globalBreadth (Equiv.Perm (Fin 4)) = 5 := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro k hk
      have hk0 : 0 < k := Nat.pos_of_mem_divisors hk
      have hle : (frobeniusSet (Equiv.Perm (Fin 4)) k).card ≤ 5 * k := by
        rcases le_or_gt k 4 with h | h
        · exact hsmall k h hk0
        · have : (frobeniusSet (Equiv.Perm (Fin 4)) k).card ≤ 24 := by
            rw [← hcard]; exact Finset.card_le_univ _
          omega
      unfold localBreadth
      rw [div_le_iff₀ (by exact_mod_cast hk0)]
      exact_mod_cast hle
    · have hmem : 2 ∈ Nat.divisors (Fintype.card (Equiv.Perm (Fin 4))) := by
        rw [hcard]; decide
      have := Finset.le_sup' (localBreadth (Equiv.Perm (Fin 4))) hmem
      have h5 : localBreadth (Equiv.Perm (Fin 4)) 2 = 5 := by
        unfold localBreadth; rw [h2]; norm_num
      rw [h5] at this
      exact this
  refine ⟨hB, ?_⟩
  unfold InClassH
  rw [hB, hcard]
  norm_num
