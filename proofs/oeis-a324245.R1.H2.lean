import OMAReductions.R_oeis_a324245_R1
import Mathlib

-- READY step oeis-a324245.R1.H2 | PR 113482 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a324245

open OMA.S_oeis_a324245

lemma c0 (q : ℕ) (hn : 0 < 64 * q + 0) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 0) < 64 * q + 0 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c1 (q : ℕ) (hn : 0 < 64 * q + 1) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 1) < 64 * q + 1 := by
  refine ⟨2, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c2 (q : ℕ) (hn : 0 < 64 * q + 2) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 2) < 64 * q + 2 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c3 (q : ℕ) (hn : 0 < 64 * q + 3) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 3) < 64 * q + 3 := by
  refine ⟨4, by norm_num, ?_⟩
  have e0 : a (64 * q + 3) = 96 * q + 5 := by unfold a; split_ifs <;> omega
  have e1 : a (96 * q + 5) = 144 * q + 8 := by unfold a; split_ifs <;> omega
  have e2 : a (144 * q + 8) = 108 * q + 6 := by unfold a; split_ifs <;> omega
  have e3 : a (108 * q + 6) = 27 * q + 1 := by unfold a; split_ifs <;> omega
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply, e0, e1, e2, e3]
  omega

lemma c4 (q : ℕ) (hn : 0 < 64 * q + 4) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 4) < 64 * q + 4 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c5 (q : ℕ) (hn : 0 < 64 * q + 5) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 5) < 64 * q + 5 := by
  refine ⟨3, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c6 (q : ℕ) (hn : 0 < 64 * q + 6) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 6) < 64 * q + 6 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c7 (q : ℕ) (hn : 0 < 64 * q + 7) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 7) < 64 * q + 7 := by
  refine ⟨4, by norm_num, ?_⟩
  have e0 : a (64 * q + 7) = 96 * q + 11 := by unfold a; split_ifs <;> omega
  have e1 : a (96 * q + 11) = 144 * q + 17 := by unfold a; split_ifs <;> omega
  have e2 : a (144 * q + 17) = 216 * q + 26 := by unfold a; split_ifs <;> omega
  have e3 : a (216 * q + 26) = 54 * q + 6 := by unfold a; split_ifs <;> omega
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply, e0, e1, e2, e3]
  omega

lemma c8 (q : ℕ) (hn : 0 < 64 * q + 8) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 8) < 64 * q + 8 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c9 (q : ℕ) (hn : 0 < 64 * q + 9) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 9) < 64 * q + 9 := by
  refine ⟨2, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c10 (q : ℕ) (hn : 0 < 64 * q + 10) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 10) < 64 * q + 10 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c11 (q : ℕ) (hn : 0 < 64 * q + 11) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 11) < 64 * q + 11 := by
  refine ⟨3, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c12 (q : ℕ) (hn : 0 < 64 * q + 12) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 12) < 64 * q + 12 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c14 (q : ℕ) (hn : 0 < 64 * q + 14) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 14) < 64 * q + 14 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c16 (q : ℕ) (hn : 0 < 64 * q + 16) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 16) < 64 * q + 16 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c17 (q : ℕ) (hn : 0 < 64 * q + 17) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 17) < 64 * q + 17 := by
  refine ⟨2, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c18 (q : ℕ) (hn : 0 < 64 * q + 18) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 18) < 64 * q + 18 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c20 (q : ℕ) (hn : 0 < 64 * q + 20) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 20) < 64 * q + 20 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c21 (q : ℕ) (hn : 0 < 64 * q + 21) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 21) < 64 * q + 21 := by
  refine ⟨3, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c22 (q : ℕ) (hn : 0 < 64 * q + 22) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 22) < 64 * q + 22 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c24 (q : ℕ) (hn : 0 < 64 * q + 24) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 24) < 64 * q + 24 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c25 (q : ℕ) (hn : 0 < 64 * q + 25) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 25) < 64 * q + 25 := by
  refine ⟨2, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c26 (q : ℕ) (hn : 0 < 64 * q + 26) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 26) < 64 * q + 26 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c27 (q : ℕ) (hn : 0 < 64 * q + 27) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 27) < 64 * q + 27 := by
  refine ⟨3, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c28 (q : ℕ) (hn : 0 < 64 * q + 28) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 28) < 64 * q + 28 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c29 (q : ℕ) (hn : 0 < 64 * q + 29) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 29) < 64 * q + 29 := by
  refine ⟨4, by norm_num, ?_⟩
  have e0 : a (64 * q + 29) = 96 * q + 44 := by unfold a; split_ifs <;> omega
  have e1 : a (96 * q + 44) = 72 * q + 33 := by unfold a; split_ifs <;> omega
  have e2 : a (72 * q + 33) = 108 * q + 50 := by unfold a; split_ifs <;> omega
  have e3 : a (108 * q + 50) = 27 * q + 12 := by unfold a; split_ifs <;> omega
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply, e0, e1, e2, e3]
  omega

lemma c30 (q : ℕ) (hn : 0 < 64 * q + 30) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 30) < 64 * q + 30 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c32 (q : ℕ) (hn : 0 < 64 * q + 32) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 32) < 64 * q + 32 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c33 (q : ℕ) (hn : 0 < 64 * q + 33) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 33) < 64 * q + 33 := by
  refine ⟨2, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c34 (q : ℕ) (hn : 0 < 64 * q + 34) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 34) < 64 * q + 34 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c36 (q : ℕ) (hn : 0 < 64 * q + 36) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 36) < 64 * q + 36 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c37 (q : ℕ) (hn : 0 < 64 * q + 37) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 37) < 64 * q + 37 := by
  refine ⟨3, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c38 (q : ℕ) (hn : 0 < 64 * q + 38) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 38) < 64 * q + 38 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c39 (q : ℕ) (hn : 0 < 64 * q + 39) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 39) < 64 * q + 39 := by
  refine ⟨4, by norm_num, ?_⟩
  have e0 : a (64 * q + 39) = 96 * q + 59 := by unfold a; split_ifs <;> omega
  have e1 : a (96 * q + 59) = 144 * q + 89 := by unfold a; split_ifs <;> omega
  have e2 : a (144 * q + 89) = 216 * q + 134 := by unfold a; split_ifs <;> omega
  have e3 : a (216 * q + 134) = 54 * q + 33 := by unfold a; split_ifs <;> omega
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply, e0, e1, e2, e3]
  omega

lemma c40 (q : ℕ) (hn : 0 < 64 * q + 40) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 40) < 64 * q + 40 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c41 (q : ℕ) (hn : 0 < 64 * q + 41) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 41) < 64 * q + 41 := by
  refine ⟨2, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c42 (q : ℕ) (hn : 0 < 64 * q + 42) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 42) < 64 * q + 42 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c43 (q : ℕ) (hn : 0 < 64 * q + 43) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 43) < 64 * q + 43 := by
  refine ⟨3, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c44 (q : ℕ) (hn : 0 < 64 * q + 44) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 44) < 64 * q + 44 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c46 (q : ℕ) (hn : 0 < 64 * q + 46) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 46) < 64 * q + 46 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c48 (q : ℕ) (hn : 0 < 64 * q + 48) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 48) < 64 * q + 48 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c49 (q : ℕ) (hn : 0 < 64 * q + 49) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 49) < 64 * q + 49 := by
  refine ⟨2, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c50 (q : ℕ) (hn : 0 < 64 * q + 50) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 50) < 64 * q + 50 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c52 (q : ℕ) (hn : 0 < 64 * q + 52) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 52) < 64 * q + 52 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c53 (q : ℕ) (hn : 0 < 64 * q + 53) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 53) < 64 * q + 53 := by
  refine ⟨3, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c54 (q : ℕ) (hn : 0 < 64 * q + 54) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 54) < 64 * q + 54 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c56 (q : ℕ) (hn : 0 < 64 * q + 56) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 56) < 64 * q + 56 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c57 (q : ℕ) (hn : 0 < 64 * q + 57) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 57) < 64 * q + 57 := by
  refine ⟨2, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c58 (q : ℕ) (hn : 0 < 64 * q + 58) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 58) < 64 * q + 58 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c59 (q : ℕ) (hn : 0 < 64 * q + 59) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 59) < 64 * q + 59 := by
  refine ⟨3, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c60 (q : ℕ) (hn : 0 < 64 * q + 60) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 60) < 64 * q + 60 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

lemma c62 (q : ℕ) (hn : 0 < 64 * q + 62) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 62) < 64 * q + 62 := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold a
  split_ifs <;> omega

theorem H2 : OMA.R_oeis_a324245_R1.H2 := by
  intro n hn hmem
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 64 ∧ n = 64 * q + r :=
    ⟨n / 64, n % 64, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 64).symm⟩
  have hm : (64 * q + r) % 64 = r := by omega
  rw [hm] at hmem
  interval_cases r
  · exact c0 q hn
  · exact c1 q hn
  · exact c2 q hn
  · exact c3 q hn
  · exact c4 q hn
  · exact c5 q hn
  · exact c6 q hn
  · exact c7 q hn
  · exact c8 q hn
  · exact c9 q hn
  · exact c10 q hn
  · exact c11 q hn
  · exact c12 q hn
  · exact absurd (by decide) hmem
  · exact c14 q hn
  · exact absurd (by decide) hmem
  · exact c16 q hn
  · exact c17 q hn
  · exact c18 q hn
  · exact absurd (by decide) hmem
  · exact c20 q hn
  · exact c21 q hn
  · exact c22 q hn
  · exact absurd (by decide) hmem
  · exact c24 q hn
  · exact c25 q hn
  · exact c26 q hn
  · exact c27 q hn
  · exact c28 q hn
  · exact c29 q hn
  · exact c30 q hn
  · exact absurd (by decide) hmem
  · exact c32 q hn
  · exact c33 q hn
  · exact c34 q hn
  · exact absurd (by decide) hmem
  · exact c36 q hn
  · exact c37 q hn
  · exact c38 q hn
  · exact c39 q hn
  · exact c40 q hn
  · exact c41 q hn
  · exact c42 q hn
  · exact c43 q hn
  · exact c44 q hn
  · exact absurd (by decide) hmem
  · exact c46 q hn
  · exact absurd (by decide) hmem
  · exact c48 q hn
  · exact c49 q hn
  · exact c50 q hn
  · exact absurd (by decide) hmem
  · exact c52 q hn
  · exact c53 q hn
  · exact c54 q hn
  · exact absurd (by decide) hmem
  · exact c56 q hn
  · exact c57 q hn
  · exact c58 q hn
  · exact c59 q hn
  · exact c60 q hn
  · exact absurd (by decide) hmem
  · exact c62 q hn
  · exact absurd (by decide) hmem

end LB5a324245

theorem OMA.solution : OMA.R_oeis_a324245_R1.H2 := LB5a324245.H2
