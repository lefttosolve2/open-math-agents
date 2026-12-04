import OMAReductions.R_oeis_a074482_R1

open OMA.S_oeis_a074482

private def bFast (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | steps + 1, k, acc => bFast n steps (k + 1) (acc + acc % (k + n))

private lemma bFast_eq (n steps k : ℕ) (hk : 1 ≤ k) :
    bFast n steps k (b n k) = b n (k + steps) := by
  induction steps generalizing k with
  | zero => simp [bFast]
  | succ s ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    change bFast n s (m + 1 + 1) (b n (m + 1) + b n (m + 1) % (m + 1 + n)) = b n (m + 1 + (s + 1))
    have hstep : b n (m + 1) + b n (m + 1) % (m + 1 + n) = b n (m + 1 + 1) := rfl
    rw [hstep, ih (m + 1 + 1) (by omega)]
    congr 1
    omega

private lemma b_eq_bFast (n j : ℕ) : b n (j + 1) = bFast n j 1 1 := by
  have h := bFast_eq n j 1 (by omega)
  have hb1 : b n 1 = 1 := rfl
  rw [hb1] at h
  rw [show j + 1 = 1 + j by omega, ← h]

theorem OMA.solution : OMA.R_oeis_a074482_R1.H1 := by
  intro n hn
  interval_cases n
  · refine ⟨396, by decide, ?_⟩; rw [b_eq_bFast]; decide +kernel
  · refine ⟨395, by decide, ?_⟩; rw [b_eq_bFast]; decide +kernel
  · refine ⟨394, by decide, ?_⟩; rw [b_eq_bFast]; decide +kernel
  · refine ⟨3, by decide, ?_⟩; rw [b_eq_bFast]; decide
  · refine ⟨10, by decide, ?_⟩; rw [b_eq_bFast]; decide
  · refine ⟨9, by decide, ?_⟩; rw [b_eq_bFast]; decide
  · refine ⟨24, by decide, ?_⟩; rw [b_eq_bFast]; decide
  · refine ⟨23, by decide, ?_⟩; rw [b_eq_bFast]; decide
  · refine ⟨28, by decide, ?_⟩; rw [b_eq_bFast]; decide
  · refine ⟨13, by decide, ?_⟩; rw [b_eq_bFast]; decide
  · refine ⟨4, by decide, ?_⟩; rw [b_eq_bFast]; decide
  · refine ⟨25, by decide, ?_⟩; rw [b_eq_bFast]; decide
  · refine ⟨24, by decide, ?_⟩; rw [b_eq_bFast]; decide
  · refine ⟨9, by decide, ?_⟩; rw [b_eq_bFast]; decide
  · refine ⟨6, by decide, ?_⟩; rw [b_eq_bFast]; decide
  · refine ⟨15, by decide, ?_⟩; rw [b_eq_bFast]; decide
