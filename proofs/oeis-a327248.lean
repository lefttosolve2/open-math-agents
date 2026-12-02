import OMAStatements.S_oeis_a327248

namespace OMA.X_oeis_a327248
open OMA.S_oeis_a327248

theorem key (n : ℕ) :
    (pell (n + 1) + pell n) ^ 2 - 2 * pell (n + 1) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp [pell]
  | succ k ih =>
    have h1 : pell (k + 2) = 2 * pell (k + 1) + pell k := rfl
    have hs : ((-1 : ℤ)) ^ (k + 1 + 1) = -(-1) ^ (k + 1) := by ring
    rw [h1, hs, ← ih]; ring

theorem pell_pos (n : ℕ) : 0 ≤ pell n ∧ 0 < pell (n + 1) := by
  induction n with
  | zero => simp [pell]
  | succ k ih =>
    have h1 : pell (k + 2) = 2 * pell (k + 1) + pell k := rfl
    exact ⟨ih.2.le, by rw [h1]; linarith [ih.1, ih.2]⟩

end OMA.X_oeis_a327248

open OMA.S_oeis_a327248 OMA.X_oeis_a327248 in
theorem OMA.solution : type_of% @OMA.S_oeis_a327248.main := by
  intro n hn
  have hz : z n ^ 2 - 1 = 2 * (x n ^ 2 - 1) := by
    have := key (2 * n)
    have hp : ((-1 : ℤ)) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; simp
    unfold z x; rw [hp] at this; linarith
  have hx : 1 < x n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e3 : pell (2 * (m + 1) + 1) = 2 * pell (2 * m + 2) + pell (2 * m + 1) := rfl
    have e2 : pell (2 * m + 2) = 2 * pell (2 * m + 1) + pell (2 * m) := rfl
    have := pell_pos (2 * m)
    unfold x; rw [e3, e2]; linarith
  refine ⟨x n ^ 2 - 1, 1, by nlinarith, one_pos, by ring, by linarith⟩
