import OMAStatements.S_oeis_a289027
import Mathlib

-- Problem: A289027: Positions of 1 in A289025; complement of A289026.
-- Upstream: formal-conjectures statements/oeis-a289027.lean:0 (declaration OMA.S_oeis_a289027.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Every iterate from the first on starts 0, 0, 1 (00 -> 0010 at the front), so the first three
letters of the word are 0, 0, 1, the first 1 is at position 3 and a(1) = 3. At n = 1 the upper
bound would say -1 + sqrt 2 < -1 + sqrt 2. -/

namespace OMA.P_oeis_a289027

open OMA.S_oeis_a289027

theorem iter_start (k : ℕ) : ∃ l, iter (k + 1) = 0 :: 0 :: 1 :: l := by
  induction k with
  | zero => exact ⟨[0], rfl⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨0 :: step (1 :: l), ?_⟩
    rw [iter, hl]
    rfl

theorem W_val (i : ℕ) (hi : i < 3) : W i = [0, 0, 1].getD i 0 := by
  have hstab : ∀ k : ℕ, 1 ≤ k → (iter k).getD i 0 = [0, 0, 1].getD i 0 := by
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨l, hl⟩ := iter_start k'
    rw [hl]
    interval_cases i <;> rfl
  have hex : ∃ v K : ℕ, ∀ k : ℕ, K ≤ k → (iter k).getD i 0 = v :=
    ⟨[0, 0, 1].getD i 0, 1, hstab⟩
  unfold W
  rw [dif_pos hex]
  obtain ⟨K, hK⟩ := Classical.choose_spec hex
  rw [← hK (max K 1) (le_max_left _ _), hstab _ (le_max_right _ _)]

theorem nth_zero_eq : Nat.nth (fun i => W i = 1) 0 = 2 := by
  have h0 : W 0 = 0 := by rw [W_val 0 (by norm_num)]; rfl
  have h1 : W 1 = 0 := by rw [W_val 1 (by norm_num)]; rfl
  have h2 : W 2 = 1 := by rw [W_val 2 (by norm_num)]; rfl
  rw [Nat.nth_zero]
  apply le_antisymm
  · exact Nat.sInf_le h2
  · apply le_csInf ⟨2, h2⟩
    intro i hi
    simp only [Set.mem_setOf_eq] at hi
    by_contra hlt
    push_neg at hlt
    interval_cases i
    · rw [h0] at hi; exact absurd hi (by norm_num)
    · rw [h1] at hi; exact absurd hi (by norm_num)

theorem a_one : a 1 = 3 := by
  unfold a
  rw [show (1 : ℕ) - 1 = 0 from rfl, nth_zero_eq]

end OMA.P_oeis_a289027

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289027.main) := by
  rintro ⟨-, h⟩
  have h1 := (h 1 le_rfl).2
  rw [OMA.P_oeis_a289027.a_one] at h1
  norm_num at h1
  linarith
