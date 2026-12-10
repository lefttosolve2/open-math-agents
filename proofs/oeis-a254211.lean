import OMAStatements.S_oeis_a254211
import Mathlib.Tactic

open OMA.S_oeis_a254211

theorem OMA.solution : type_of% @OMA.S_oeis_a254211.main := fun B => by
  have np {m n : ℕ} (h1 : m ∣ n := by omega) (h2 : 2 ≤ m := by decide) (h3 : m < n := by omega) : ¬ n.Prime :=
    Nat.not_prime_of_dvd_of_lt h1 h2 h3
  let cp (w : List ℕ) (k : ℕ) : List ℕ := (List.replicate k w).flatten
  have cps (w : List ℕ) (k : ℕ) : cp w (k + 1) = w ++ cp w k := by simp [cp, List.replicate_succ]
  have fs (k : ℕ) (t : List ℕ) (h : validSteps 2 t) : validSteps 2 (cp [3, 1, 2] k ++ t) := by
    induction k with | zero => simpa [cp] using h | succ k ih => simpa [cps, validSteps] using ih
  have bs (k : ℕ) (t : List ℕ) (h : validSteps 3 t) : validSteps 3 (cp [2, 1, 3] k ++ t) := by
    induction k with | zero => simpa [cp] using h | succ k ih => simpa [cps, validSteps] using ih
  let av := sumsSatisfy fun x => ¬ x.Prime
  have fsu (k s : ℕ) (t : List ℕ) (hs : 6 ∣ s) (hp : 6 ≤ s) (h : av (s + 6 * k) t) : av s (cp [3, 1, 2] k ++ t) := by
    induction k generalizing s with
    | zero => simpa [cp] using h
    | succ k ih =>
      rw [cps, List.append_assoc]; change ¬ (s + 3).Prime ∧ ¬ (s + 3 + 1).Prime ∧ ¬ (s + 3 + 1 + 2).Prime ∧ _
      exact ⟨np (m := 3), np (m := 2), np (m := 2), ih (s + 3 + 1 + 2) (by omega) (by omega) (by convert h using 1; omega)⟩
  have bsu (k s : ℕ) (t : List ℕ) (hs : 6 ∣ s) (hp : 6 ≤ s) (h : av (s + 6 * k) t) : av s (cp [2, 1, 3] k ++ t) := by
    induction k generalizing s with
    | zero => simpa [cp] using h
    | succ k ih =>
      rw [cps, List.append_assoc]; change ¬ (s + 2).Prime ∧ ¬ (s + 2 + 1).Prime ∧ ¬ (s + 2 + 1 + 3).Prime ∧ _
      exact ⟨np (m := 2), np (m := 3), np (m := 2), ih (s + 2 + 1 + 3) (by omega) (by omega) (by convert h using 1; omega)⟩
  let half k := [1, 3, 2] ++ cp [3, 1, 2] k ++ [3, 2, 3]
  let word k := half k ++ [2] ++ (half k).reverse
  have we (k : ℕ) : word k = [1, 3, 2] ++ (cp [3, 1, 2] k ++ ([3, 2, 3, 2, 3, 2, 3] ++ (cp [2, 1, 3] k ++ [2, 3, 1]))) := by
    simp [word, half, cp, List.reverse_append, List.reverse_flatten, List.append_assoc]
  have ws (t : ℕ) : av 0 (word (35 * t + 11)) := by
    rw [we]; change ¬ Nat.Prime 1 ∧ ¬ Nat.Prime 4 ∧ ¬ Nat.Prime 6 ∧ _
    refine ⟨by decide, by decide, by decide, fsu (35 * t + 11) 6 _ (by decide) (by decide) ?_⟩
    change ¬ (6 + 6 * (35 * t + 11) + 3).Prime ∧ ¬ (6 + 6 * (35 * t + 11) + 3 + 2).Prime ∧
      ¬ (6 + 6 * (35 * t + 11) + 3 + 2 + 3).Prime ∧ ¬ (6 + 6 * (35 * t + 11) + 3 + 2 + 3 + 2).Prime ∧
      ¬ (6 + 6 * (35 * t + 11) + 3 + 2 + 3 + 2 + 3).Prime ∧ ¬ (6 + 6 * (35 * t + 11) + 3 + 2 + 3 + 2 + 3 + 2).Prime ∧
      ¬ (6 + 6 * (35 * t + 11) + 3 + 2 + 3 + 2 + 3 + 2 + 3).Prime ∧ _
    refine ⟨np (m := 3), np (m := 7), np (m := 2), np (m := 2), np (m := 5), np (m := 3), np (m := 2),
      bsu (35 * t + 11) _ _ (by omega) (by omega) ?_⟩
    change ¬ (_ + 2).Prime ∧ ¬ (_ + 2 + 3).Prime ∧ ¬ (_ + 2 + 3 + 1).Prime ∧ True
    exact ⟨np (m := 2), np (m := 7), np (m := 2), trivial⟩
  have lc (w : List ℕ) (k : ℕ) : (cp w k).length = k * w.length := by
    induction k with | zero => simp [cp] | succ k ih => simp [cps, ih, Nat.succ_mul, Nat.add_comm]
  let k := 35 * B + 11
  refine ⟨word k, ?_, ?_, ws B, ?_⟩
  · simp [word, half, lc, k]; omega
  · rw [we]; simp only [List.cons_append, List.nil_append, validSteps]; norm_num
    refine fs k _ (by norm_num [validSteps]; exact bs k _ (by norm_num [validSteps]))
  · rw [show (word k).reverse = word k by simp [word, List.append_assoc]]; exact ws B
