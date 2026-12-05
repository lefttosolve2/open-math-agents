import OMAStatements.S_mo_447278
import Mathlib

-- Proof against the statement in pull request 122530: computable list versions of the
-- Eulerian triangle and of the Bernoulli recursion, proved equal to the definitions, then a
-- kernel check of the 31 cases.

namespace OMA.S_mo_447278.W

def eulRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let L := eulRow n
    (List.range (n + 2)).map fun k =>
      match k with
      | 0 => 1 * L.getD 0 0
      | j + 1 => (j + 2) * L.getD (j + 1) 0 + (n - j) * L.getD j 0

theorem eul_zero : ∀ n k, n < k → OMA.S_mo_447278.eulerian n k = 0 := by
  intro n
  induction n with
  | zero => intro k hk; obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; rfl
  | succ n ih =>
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [OMA.S_mo_447278.eulerian]
    rw [ih (j + 1) (by omega), ih j (by omega)]
    simp

theorem eulRow_len : ∀ n, (eulRow n).length = n + 1 := by
  intro n
  cases n with
  | zero => rfl
  | succ n => simp [eulRow]

theorem eulRow_eq : ∀ n k, (eulRow n).getD k 0 = OMA.S_mo_447278.eulerian n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ j => simp [eulRow, OMA.S_mo_447278.eulerian]
  | succ n ih =>
    intro k
    by_cases hk : k < n + 2
    · simp only [eulRow]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
      have ih' : ∀ k, (eulRow n)[k]?.getD 0 = OMA.S_mo_447278.eulerian n k := by
        intro k; rw [← List.getD_eq_getElem?_getD]; exact ih k
      cases k with
      | zero => simp [ih', OMA.S_mo_447278.eulerian]
      | succ j => simp [ih', OMA.S_mo_447278.eulerian]
    · rw [eul_zero (n + 1) k (by omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [eulRow_len]; omega)]
      rfl

def stepB (L : List ℚ) : List ℚ :=
  L ++ [1 - ∑ k ∈ Finset.range L.length,
    (L.length.choose k : ℚ) / ((L.length : ℚ) - k + 1) * L.getD k 0]

def bl : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => stepB (bl n)

theorem bl_len : ∀ n, (bl n).length = n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [bl, stepB, ih]

theorem bl_eq : ∀ n k, k ≤ n → (bl n).getD k 0 = bernoulli' k := by
  intro n
  induction n with
  | zero => intro k hk; obtain rfl : k = 0 := by omega
            simp [bl]
  | succ n ih =>
    intro k hk
    simp only [bl, stepB]
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · rw [List.getD_append _ _ _ _ (by rw [bl_len]; exact h)]
      exact ih k (by omega)
    · obtain rfl : k = n + 1 := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [bl_len])]
      rw [bl_len, Nat.sub_self]
      simp only [List.getD_cons_zero]
      rw [bernoulli'_def (n + 1)]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih i (by simp at hi; omega)]

def bracketR (n k : ℕ) : ℕ := ((Finset.range (n + 1)).lcm fun j => n.choose j) / n.choose k

def rhsR (n : ℕ) : ℚ := ((∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k *
      ((bracketR n k * (eulRow n).getD k 0 : ℕ) : ℤ) : ℤ) : ℚ) /
      (((Finset.range (n + 1)).lcm fun k => k + 1 : ℕ) : ℚ)

set_option maxRecDepth 100000 in
theorem chk : ∀ n < 31, (bl 30).getD n 0 = rhsR n := by decide +kernel

theorem sol : ∀ n : ℕ, n ≤ 30 →
    bernoulli' n = ((∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k *
      (OMA.S_mo_447278.T n k : ℤ) : ℤ) : ℚ) /
      (((Finset.range (n + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  intro n hn
  rw [← bl_eq 30 n hn, chk n (by omega)]
  unfold rhsR OMA.S_mo_447278.T OMA.S_mo_447278.bracket bracketR
  simp only [eulRow_eq]

end OMA.S_mo_447278.W

theorem OMA.solution : type_of% @OMA.S_mo_447278.main := OMA.S_mo_447278.W.sol