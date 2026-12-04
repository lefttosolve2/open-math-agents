import OMAStatements.S_oeis_a240222
import Mathlib

open OMA.S_oeis_a240222

theorem OMA.run_append (l1 l2 : List Step) (m : ℕ) :
    run (l1 ++ l2) m = (run l1 m).bind (run l2) := by
  induction l1 generalizing m with
  | nil => simp [run]
  | cons s ss ih =>
    simp only [List.cons_append, run]
    cases step s m with
    | none => simp
    | some x => simp [ih]

theorem OMA.run_udd (m : ℕ) :
    run [Step.u, Step.d, Step.d] m = if m % 4 = 1 then some ((3 * m + 1) / 4) else none := by
  by_cases h1 : m % 2 = 1
  · by_cases h2 : m % 4 = 1
    · have e1 : (3 * m + 1) % 2 = 0 := by omega
      have e2 : (3 * m + 1) / 2 % 2 = 0 := by omega
      have e3 : (3 * m + 1) / 2 / 2 = (3 * m + 1) / 4 := by omega
      simp [run, step, h1, h2, e1, e2, e3]
    · have e1 : (3 * m + 1) % 2 = 0 := by omega
      have e2 : ¬ ((3 * m + 1) / 2 % 2 = 0) := by omega
      simp [run, step, h1, h2, e1, e2]
  · have h2 : ¬ m % 4 = 1 := by omega
    simp [run, step, h1, h2]

theorem OMA.run_ud (m : ℕ) :
    run [Step.u, Step.d] m = if m % 2 = 1 then some ((3 * m + 1) / 2) else none := by
  by_cases h1 : m % 2 = 1
  · have e1 : (3 * m + 1) % 2 = 0 := by omega
    simp [run, step, h1, e1]
  · simp [run, step, h1]

theorem OMA.word_succ (k : ℕ) :
    word (k + 2) = [Step.u, Step.d, Step.d] ++ word (k + 1) := by
  simp [word, List.replicate_succ]

theorem OMA.key (n : ℕ) : ∀ m : ℕ,
    (Follows (n + 1) m ↔ ∃ k : ℕ, m = 1 + 2 ^ (2 * n + 1) * k) := by
  induction n with
  | zero =>
    intro m
    have hw : word 1 = [Step.u, Step.d] := by simp [word]
    simp only [Follows, hw, OMA.run_ud]
    constructor
    · intro h
      by_cases h1 : m % 2 = 1
      · exact ⟨m / 2, by simp; omega⟩
      · simp [h1] at h
    · rintro ⟨k, rfl⟩
      have : (1 + 2 ^ (2 * 0 + 1) * k) % 2 = 1 := by simp
      simp [this]
  | succ n ih =>
    intro m
    have hw := OMA.word_succ n
    have hc : 2 ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add]; ring
    have hcop : Nat.Coprime (2 ^ (2 * n + 1)) 3 :=
      Nat.Coprime.pow_left _ (by decide)
    rw [hc]
    generalize hC : 2 ^ (2 * n + 1) = c at ih hcop
    unfold Follows at ih ⊢
    rw [hw, OMA.run_append, OMA.run_udd]
    constructor
    · intro h
      by_cases h4 : m % 4 = 1
      · simp only [h4, if_true, Option.bind_some] at h
        obtain ⟨k, hk⟩ := (ih _).1 h
        have h3 : 3 * (m / 4) = c * k := by omega
        have hd : c ∣ (m / 4) * 3 := ⟨k, by rw [mul_comm]; exact h3⟩
        obtain ⟨j, hj⟩ := hcop.dvd_of_dvd_mul_right hd
        refine ⟨j, ?_⟩
        rw [mul_assoc, ← hj]
        omega
      · simp [h4] at h
    · rintro ⟨k, rfl⟩
      have h4 : (1 + 4 * c * k) % 4 = 1 := by
        rw [mul_assoc]; omega
      simp only [h4, if_true, Option.bind_some]
      apply (ih _).2
      refine ⟨3 * k, ?_⟩
      have : 4 * c * k = 4 * (c * k) := by ring
      rw [this, show c * (3 * k) = 3 * (c * k) by ring]
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a240222.main := by
  intro n hn m
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [OMA.key n']
  have : 2 * (n' + 1) - 1 = 2 * n' + 1 := by omega
  simp only [M, this]
