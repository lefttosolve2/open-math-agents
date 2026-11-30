import OMAStatements.S_oeis_a240222
import Mathlib

namespace OMA.X_oeis_a240222
open OMA.S_oeis_a240222

theorem run_append (l₁ l₂ : List Step) (m : ℕ) :
    run (l₁ ++ l₂) m = (run l₁ m).bind (run l₂) := by
  induction l₁ generalizing m with
  | nil => simp [run]
  | cons s ss ih =>
    simp only [List.cons_append, run]
    cases step s m with
    | none => simp
    | some x => simp [ih]

theorem word_succ (n : ℕ) : word (n + 2) = [Step.u, Step.d, Step.d] ++ word (n + 1) := by
  simp [word, List.replicate_succ]

theorem run_udd (m : ℕ) :
    run [Step.u, Step.d, Step.d] m = if m % 4 = 1 then some ((3 * m + 1) / 4) else none := by
  simp only [run, step]
  by_cases h1 : m % 2 = 1
  · simp only [h1, if_true, Option.bind_some]
    by_cases h2 : (3 * m + 1) % 2 = 0
    · simp only [h2, if_true, Option.bind_some]
      by_cases h3 : (3 * m + 1) / 2 % 2 = 0
      · simp only [h3, if_true, Option.bind_some]
        have : m % 4 = 1 := by omega
        simp [this]; omega
      · simp only [h3, if_false, Option.bind_none]
        have : m % 4 ≠ 1 := by omega
        simp [this]
    · omega
  · simp only [h1, if_false, Option.bind_none]
    have : m % 4 ≠ 1 := by omega
    simp [this]

theorem key (n : ℕ) : ∀ m : ℕ, Follows (n + 1) m ↔ ∃ k : ℕ, m = 1 + 2 ^ (2 * n + 1) * k := by
  induction n with
  | zero =>
    intro m
    simp only [Follows]
    rw [show word (0 + 1) = [Step.u, Step.d] from rfl]
    simp only [run, step]
    by_cases h : m % 2 = 1
    · simp only [h, if_true, Option.bind_some]
      have : (3 * m + 1) % 2 = 0 := by omega
      simp only [this, if_true, Option.bind_some, Option.isSome_some, true_iff]
      exact ⟨m / 2, by omega⟩
    · simp only [h, if_false, Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨k, rfl⟩; omega
  | succ n ih =>
    intro m
    have hw : Follows (n + 2) m ↔ m % 4 = 1 ∧ Follows (n + 1) ((3 * m + 1) / 4) := by
      simp only [Follows]
      rw [word_succ, run_append, run_udd]
      by_cases h : m % 4 = 1
      · simp [h]
      · simp [h]
    rw [hw, ih]
    have hP : 2 ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by ring
    rw [hP]
    have hcop : Nat.Coprime 3 (2 ^ (2 * n + 1)) := Nat.Coprime.pow_right _ (by norm_num)
    generalize 2 ^ (2 * n + 1) = P at *
    constructor
    · rintro ⟨h4, k, hk⟩
      have hdvd : 3 ∣ P * k := ⟨m / 4, by omega⟩
      obtain ⟨j, rfl⟩ := hcop.dvd_of_dvd_mul_left hdvd
      exact ⟨j, by
        have : P * (3 * j) = 3 * (P * j) := by ring
        have : 4 * P * j = 4 * (P * j) := by ring
        omega⟩
    · rintro ⟨k, rfl⟩
      have : 4 * P * k = 4 * (P * k) := by ring
      have : P * (3 * k) = 3 * (P * k) := by ring
      refine ⟨by omega, 3 * k, ?_⟩
      omega

end OMA.X_oeis_a240222

theorem OMA.solution : type_of% @OMA.S_oeis_a240222.main := by
  intro n hn m
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [OMA.X_oeis_a240222.key n]
  simp only [OMA.S_oeis_a240222.M]
  have : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  rw [this]
