import OMAStatements.S_oeis_a092097

open OMA.S_oeis_a092097
open Finset

private theorem product_lower (l : List ℕ) (hp : ∀ p ∈ l, p.Prime) :
    2 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have h := Nat.mul_le_mul (hp p (by simp)).two_le (ih (by aesop))
    simpa [pow_succ', List.prod_cons] using h

private theorem product_next (l : List ℕ) (hp : ∀ p ∈ l, p.Prime) :
    l.prod = 2 ^ l.length ∨ 3 * 2 ^ l.length ≤ 2 * l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hpl : ∀ q ∈ l, q.Prime := by aesop
    have h := (hp p (by simp)).two_le
    simp only [List.prod_cons, List.length_cons, pow_succ]
    by_cases e : p = 2
    · subst p
      rcases ih hpl with hi | hi <;> omega
    · right
      have hl := product_lower l hpl
      have hp3 : 3 ≤ p := by omega
      have hmul := Nat.mul_le_mul hp3 hl
      omega

private theorem product_cases (l : List ℕ) (hp : ∀ p ∈ l, p.Prime)
    (h : l.prod < 2 ^ (l.length + 1)) :
    l.prod = 2 ^ l.length ∨ 2 * l.prod = 3 * 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hpl : ∀ q ∈ l, q.Prime := by aesop
    have hp2 := (hp p (by simp)).two_le
    simp only [List.prod_cons, List.length_cons, pow_succ] at h ⊢
    by_cases e : p = 2
    · subst p
      have h' : l.prod < 2 ^ (l.length + 1) := by rw [pow_succ]; omega
      rcases ih hpl h' with hi | hi <;> omega
    · have hp3 : 3 ≤ p := by omega
      have hl := product_lower l hpl
      have hp4 : p < 4 := by
        by_contra! hh
        have := Nat.mul_le_mul hh hl
        omega
      have he : p = 3 := by omega
      subst p
      rcases product_next l hpl with hi | hi <;> omega

private theorem stable (m : ℕ) (hm : 1 ≤ m) : count m 0 = 2 := by
  classical
  cases m with
  | zero => omega
  | succ m =>
    unfold count
    have he : ((Ico (2^(m+1)) (2^(m+1+1))).filter fun k =>
        ∃ l : List ℕ, l.length = m+1 - 0 ∧ (∀ p ∈ l, Nat.Prime p) ∧ l.prod = k)
        = {2^(m+1), 3*2^m} := by
      ext k
      simp only [mem_filter, mem_Ico, Nat.sub_zero, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨_, hhi⟩, l, hl, hp, rfl⟩
        have h' : l.prod < 2^(l.length + 1) := by rwa [hl]
        have hcases := product_cases l hp h'
        rw [hl, pow_succ] at hcases
        rw [pow_succ]
        omega
      · have hpos : 0 < 2^m := by positivity
        rw [pow_succ, pow_succ]
        rintro (rfl | rfl)
        · refine ⟨⟨by omega, by omega⟩, List.replicate (m+1) 2, ?_, ?_, ?_⟩
          · simp [Nat.prime_two]
          · simp [Nat.prime_two]
          · simp [pow_succ]
        · refine ⟨⟨by omega, by omega⟩, 3 :: List.replicate m 2, ?_, ?_, ?_⟩
          · simp [Nat.prime_two]
          · intro p hp
            simp at hp
            rcases hp with rfl | ⟨_, rfl⟩ <;> decide
          · simp [Nat.prime_two]
    rw [he, card_insert_of_notMem]
    · simp
    · have hpos : 0 < 2 ^ m := by positivity
      simp only [mem_singleton, pow_succ]
      omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a092097.main) := by
  intro h
  have h1 : 1 ∈ {m : ℕ | 0 ≤ m ∧ ∀ j ≥ m, count j 0 = count m 0} :=
    ⟨by omega, fun j hj => (stable j hj).trans (stable 1 (by omega)).symm⟩
  have hc := (h 0).2 h1
  norm_num [predictedStart] at hc
