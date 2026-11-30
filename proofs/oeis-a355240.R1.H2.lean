import OMAReductions.R_oeis_a355240_R1
import Mathlib

-- READY step oeis-a355240.R1.H2 | PR 126324 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a355240

open OMA.S_oeis_a355240

theorem adj_eq (k L : ℕ) (h1 : 1 ≤ L)
    (hL : Nat.iterate collatz L k = k - 1 ∨ Nat.iterate collatz L k = k + 1)
    (hmin : ∀ t < L, 1 ≤ t → ¬ (Nat.iterate collatz t k = k - 1 ∨ Nat.iterate collatz t k = k + 1)) :
    hitAdj k = L := by
  unfold hitAdj
  apply le_antisymm
  · exact Nat.sInf_le ⟨h1, hL⟩
  · refine le_csInf ⟨L, h1, hL⟩ fun t ht => ?_
    obtain ⟨ht1, ht⟩ := ht
    by_contra hc
    exact hmin t (by omega) ht1 ht

theorem one_gt (k L : ℕ) (hmin : ∀ t < L + 1, 1 ≤ t → Nat.iterate collatz t k ≠ 1) :
    L < hitOne k ∨ hitOne k = 0 := by
  unfold hitOne
  by_cases hne : {t : ℕ | 1 ≤ t ∧ Nat.iterate collatz t k = 1}.Nonempty
  · left
    have hm := Nat.sInf_mem hne
    by_contra hc
    exact hmin _ (by omega) hm.1 hm.2
  · right
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Nat.sInf_empty]

theorem counted (k L : ℕ) (hk : 5 ≤ k) (h1 : 1 ≤ L)
    (hL : Nat.iterate collatz L k = k - 1 ∨ Nat.iterate collatz L k = k + 1)
    (hmin : ∀ t < L, 1 ≤ t → ¬ (Nat.iterate collatz t k = k - 1 ∨ Nat.iterate collatz t k = k + 1))
    (hone : ∀ t < L + 1, 1 ≤ t → Nat.iterate collatz t k ≠ 1) : Counted k L := by
  have e := adj_eq k L h1 hL hmin
  refine ⟨hk, by rw [e]; exact h1, ?_, e.symm⟩
  rw [e]
  exact one_gt k L hone

set_option maxRecDepth 100000 in
theorem H2 : OMA.R_oeis_a355240_R1.H2 := by
  intro L hL
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, counted 5 3 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨11, counted 11 8 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨7, counted 7 13 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨159, counted 159 44 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨91, counted 91 75 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨47, counted 47 88 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨41, counted 41 101 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨487, counted 487 119 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

end LB5a355240

theorem OMA.solution : OMA.R_oeis_a355240_R1.H2 := LB5a355240.H2
