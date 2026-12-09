import OMAReductions.R_oeis_a003001_R1_H2_R1_H1_R1

open OMA.S_oeis_a003001

private theorem single {n : ℕ} (h : n < 10) : p10 n = n := by
  by_cases hz : n = 0
  · simp [hz, p10]
  · simp [p10, hz, Nat.digits_of_lt 10 n hz h]

private theorem splitDigit {n : ℕ} (h : 10 ≤ n) :
    p10 n = (n % 10) * p10 (n / 10) := by
  have hn : n ≠ 0 := by omega
  have hd : n / 10 ≠ 0 := by omega
  simp only [p10, if_neg hn, if_neg hd]
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn, List.prod_cons]

-- Read the trailing digits first, returning immediately when a zero is found.
private def scan : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, n =>
    if n < 10 then some n else if n % 10 = 0 then some 0
    else (scan fuel (n / 10)).map (fun x => (n % 10) * x)

private theorem scan_ok {fuel n x : ℕ} (h : scan fuel n = some x) : p10 n = x := by
  induction fuel generalizing n x with
  | zero => simp [scan] at h
  | succ fuel ih =>
    rw [scan] at h
    split at h
    next hsmall => simpa [single hsmall] using h
    next hlarge =>
      rw [splitDigit (by omega)]
      split at h
      next hzero => simpa [hzero] using h
      next =>
        cases e : scan fuel (n / 10) with
        | none => simp [e] at h
        | some y => simpa [e, ih e] using h

-- A depleted scan rejects the candidate, so the soundness proof needs no size bound.
private def reaches : ℕ → ℕ → Bool
  | 0, n => decide (n < 10)
  | fuel + 1, n =>
    if n < 10 then true else
      match scan 48 n with
      | none => false
      | some m => reaches fuel m

private theorem reaches_ok {k n : ℕ} (h : reaches k n = true) : p10^[k] n < 10 := by
  induction k generalizing n with
  | zero => simpa [reaches] using h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    rw [reaches] at h
    split at h
    next hn =>
      rw [single hn, Function.iterate_fixed (single hn)]
      exact hn
    next =>
      cases e : scan 48 n with
      | none => simp [e] at h
      | some m =>
        rw [scan_ok e]
        exact ih (by simpa [e] using h)

set_option maxHeartbeats 10000000 in
/-- The exponent triples in this box that need all ten digit-product steps. -/
theorem OMA.digit_product_sharp_cases {a b d : ℕ} (ha : a ≤ 40) (hb : b ≤ 30) (hd : d ≤ 20) :
    10 ≤ p10^[9] (2 ^ a * 3 ^ b * 7 ^ d) ↔
      (a = 4 ∧ b = 20 ∧ d = 5) ∨ (a = 19 ∧ b = 4 ∧ d = 6) := by
  constructor
  · intro h
    have checked : ∀ i : Fin 41, ∀ j : Fin 31, ∀ k : Fin 21,
        ((i.val = 4 ∧ j.val = 20 ∧ k.val = 5) ∨
         (i.val = 19 ∧ j.val = 4 ∧ k.val = 6)) ∨
         reaches 9 (2 ^ i.val * 3 ^ j.val * 7 ^ k.val) = true := by
      intro i
      fin_cases i <;> decide +kernel
    rcases checked ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨d, by omega⟩ with cases | quick
    · exact cases
    · exact False.elim ((Nat.not_lt_of_ge h) (reaches_ok quick))
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a003001_R1_H2_R1_H1_R1.H1 := by
  intro a b d ha hb hd
  by_cases slow : 10 ≤ p10^[9] (2 ^ a * 3 ^ b * 7 ^ d)
  · rcases (OMA.digit_product_sharp_cases ha hb hd).mp slow with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide +kernel
  · have small : p10^[9] (2 ^ a * 3 ^ b * 7 ^ d) < 10 := by omega
    change p10^[9 + 1] _ < 10
    rw [Function.iterate_succ_apply', single small]
    exact small
