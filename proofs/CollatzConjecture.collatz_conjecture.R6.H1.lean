import OMAReductions.R_CollatzConjecture_collatz_conjecture_R6

-- Proof of CollatzConjecture.collatz_conjecture.R6.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `CollatzConjecture.collatz_conjecture.R6.H1`

Proves:
1. For every `n ≥ 2` with `n % 4 ≠ 3`: if `n` is even then `collatzStep n = n / 2 < n` (1 step);
   if `n ≡ 1 (mod 4)` (`n = 4k + 1`, `k ≥ 1`) then `collatzStep^[3] n = 3k + 1 < n` (3 steps).
2. `collatzStep` preserves positivity (`0 < n → 0 < collatzStep^[m] n`), so finite stopping
   time for all `n ≥ 2` implies every `n > 0` reaches `1` by strong induction on `n`.
-/

namespace OMA.P_CollatzConjecture_collatz_conjecture_R6_H1

open CollatzConjecture

lemma collatzStep_even {n : ℕ} (h : Even n) : collatzStep n = n / 2 := by
  unfold collatzStep
  exact if_pos h

lemma collatzStep_odd {n : ℕ} (h : ¬ Even n) : collatzStep n = 3 * n + 1 := by
  unfold collatzStep
  exact if_neg h

lemma collatzStep_pos {n : ℕ} (hn : 0 < n) : 0 < collatzStep n := by
  unfold collatzStep
  split_ifs with he
  · obtain ⟨k, rfl⟩ := he; omega
  · omega

lemma collatzStep_iter_pos {n : ℕ} (hn : 0 < n) (m : ℕ) : 0 < collatzStep^[m] n := by
  induction m with
  | zero => exact hn
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact collatzStep_pos ih

lemma drop_mod_four (n : ℕ) (hn2 : 2 ≤ n) (hmod : n % 4 ≠ 3) :
    ∃ m : ℕ, collatzStep^[m] n < n := by
  by_cases he : Even n
  · refine ⟨1, ?_⟩
    rw [Function.iterate_one, collatzStep_even he]
    omega
  · have h1 : n % 4 = 1 := by
      have hodd : n % 2 = 1 := by
        rw [even_iff_two_dvd] at he
        omega
      omega
    let k : ℕ := n / 4
    have hn_eq : n = 4 * k + 1 := by omega
    have hk1 : 1 ≤ k := by omega
    have hs1 : collatzStep n = 12 * k + 4 := by
      rw [collatzStep_odd he, hn_eq]; ring
    have hs2 : collatzStep (12 * k + 4) = 6 * k + 2 := by
      rw [collatzStep_even ⟨6 * k + 2, by ring⟩]; omega
    have hs3 : collatzStep (6 * k + 2) = 3 * k + 1 := by
      rw [collatzStep_even ⟨3 * k + 1, by ring⟩]; omega
    refine ⟨3, ?_⟩
    show collatzStep (collatzStep (collatzStep n)) < n
    rw [hs1, hs2, hs3]
    omega

lemma reach_one_of_drop (hdrop : ∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, collatzStep^[m] n < n) :
    ∀ n : ℕ, n > 0 → ∃ m : ℕ, collatzStep^[m] n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · exact ⟨0, by simp [hn1]⟩
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨m1, hm1⟩ := hdrop n hn2
      have hpos : 0 < collatzStep^[m1] n := collatzStep_iter_pos hn m1
      obtain ⟨m2, hm2⟩ := ih (collatzStep^[m1] n) hm1 hpos
      refine ⟨m2 + m1, ?_⟩
      rw [Function.iterate_add_apply]
      exact hm2

end OMA.P_CollatzConjecture_collatz_conjecture_R6_H1

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R6.H1 :=
  ⟨OMA.P_CollatzConjecture_collatz_conjecture_R6_H1.drop_mod_four,
   OMA.P_CollatzConjecture_collatz_conjecture_R6_H1.reach_one_of_drop⟩
