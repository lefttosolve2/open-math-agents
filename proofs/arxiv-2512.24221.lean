import OMAStatements.S_arxiv_2512_24221
import Mathlib

open OMA.S_arxiv_2512_24221 in
theorem OMA.nimCopies_eq (g : ℕ) : ∀ n : ℕ, nimCopies n g = if n % 2 = 0 then 0 else g := by
  intro n
  induction n with
  | zero => simp [nimCopies]
  | succ k ih =>
    rw [nimCopies, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have : (k + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (k + 1) % 2 = 0 := by omega
      simp [h, this]

open OMA.S_arxiv_2512_24221 in
theorem OMA.starValue_eq (n : ℕ) (hn : 0 < n) : starValue n = if n % 2 = 0 then 2 else 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [starValue, OMA.nimCopies_eq]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have : (k + 1) % 2 = 1 := by omega
    simp [h, this, mex]
  · have : (k + 1) % 2 = 0 := by omega
    simp [h, this, mex]

open OMA.S_arxiv_2512_24221 in
theorem OMA.treeValue_eq (m : ℕ) (hm : 0 < m) : ∀ k : ℕ,
    treeValue m (k + 1) = if m % 2 = 0 then 1 else if (k + 1) % 2 = 0 then 3 else 2 := by
  intro k
  induction k with
  | zero =>
    rw [treeValue, OMA.nimCopies_eq, OMA.nimCopies_eq, OMA.nimCopies_eq, OMA.starValue_eq m hm]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have : (m - 1) % 2 = 1 := by omega
      simp [h, this, treeValue, mex]
    · have : (m - 1) % 2 = 0 := by omega
      simp [h, this, treeValue, mex]
  | succ k ih =>
    rw [treeValue, OMA.nimCopies_eq, OMA.nimCopies_eq, OMA.nimCopies_eq, OMA.starValue_eq m hm, ih]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have h1 : (m - 1) % 2 = 1 := by omega
      have h2 : ((k + 1 + 1) * m) % 2 = 0 := by rw [Nat.mul_mod, h]; simp
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have : (k + 1) % 2 = 1 := by omega
        simp [h, h1, h2, hk, this, mex]
      · have : (k + 1) % 2 = 0 := by omega
        simp [h, h1, h2, hk, this, mex]
    · have h1 : (m - 1) % 2 = 0 := by omega
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have : (k + 1) % 2 = 1 := by omega
        have h3 : (k + 1 + 1) % 2 = 0 := by omega
        have h2 : ((k + 1 + 1) * m) % 2 = 0 := by rw [Nat.mul_mod, h3]; simp
        simp [h, h1, h2, h3, hk, this, mex]
      · have : (k + 1) % 2 = 0 := by omega
        have h3 : (k + 1 + 1) % 2 = 1 := by omega
        have h2 : ((k + 1 + 1) * m) % 2 = 1 := by rw [Nat.mul_mod, h3, h]
        simp [h, h1, h2, h3, hk, this, mex]

open OMA.S_arxiv_2512_24221 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24221.main := by
  refine ⟨OMA.starValue_eq, ?_⟩
  intro n m hn hm
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact OMA.treeValue_eq m hm k
