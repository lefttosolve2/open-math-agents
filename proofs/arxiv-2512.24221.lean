import OMAStatements.S_arxiv_2512_24221
import Mathlib

namespace OMA.W279A

open OMA.S_arxiv_2512_24221

theorem nimCopies_eq (k g : ℕ) : nimCopies k g = if k % 2 = 0 then 0 else g := by
  induction k with
  | zero => simp [nimCopies]
  | succ n ih =>
    rw [nimCopies, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have : (n + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (n + 1) % 2 = 0 := by omega
      simp [h, this]

theorem tree_even (m : ℕ) (hm : m % 2 = 0) (hm0 : 0 < m) : ∀ n, treeValue m n = 1 := by
  intro n
  induction n with
  | zero => simp [treeValue]
  | succ n ih =>
    rw [treeValue, ih, nimCopies_eq, nimCopies_eq, nimCopies_eq]
    have h1 : (n + 1) * m % 2 = 0 := by rw [Nat.mul_mod, hm]; simp
    have h2 : (m - 1) % 2 = 1 := by omega
    have h3 : starValue m = 2 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [starValue, nimCopies_eq]
      have : k % 2 = 1 := by omega
      simp [this, mex]
    rw [h1, h2, h3]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, mex]

theorem tree_odd (m : ℕ) (hm : m % 2 = 1) :
    ∀ n, treeValue m (n + 1) = if (n + 1) % 2 = 0 then 3 else 2 := by
  have h2 : (m - 1) % 2 = 0 := by omega
  have h3 : starValue m = 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [starValue, nimCopies_eq]
    have : k % 2 = 0 := by omega
    simp [this, mex]
  intro n
  induction n with
  | zero =>
    rw [treeValue, nimCopies_eq, nimCopies_eq, nimCopies_eq, h2, h3]
    simp [treeValue, hm, mex]
  | succ n ih =>
    rw [treeValue, ih, nimCopies_eq, nimCopies_eq, nimCopies_eq, h2, h3]
    have h1 : (n + 1 + 1) * m % 2 = (n + 1 + 1) % 2 := by
      rw [Nat.mul_mod, hm]; simp
    rw [h1]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have e1 : (n + 1) % 2 = 1 := by omega
      have e2 : (n + 1 + 1) % 2 = 0 := by omega
      simp [e1, e2, mex]
    · have e1 : (n + 1) % 2 = 0 := by omega
      have e2 : (n + 1 + 1) % 2 = 1 := by omega
      simp [e1, e2, mex]

end OMA.W279A

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24221.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [OMA.S_arxiv_2512_24221.starValue, OMA.W279A.nimCopies_eq]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have e : (k + 1) % 2 = 1 := by omega
      simp [h, e, OMA.S_arxiv_2512_24221.mex]
    · have e : (k + 1) % 2 = 0 := by omega
      simp [h, e, OMA.S_arxiv_2512_24221.mex]
  · intro n m hn hm
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · simp [h, OMA.W279A.tree_even m h hm n]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [OMA.W279A.tree_odd m h k]
      simp [h]
