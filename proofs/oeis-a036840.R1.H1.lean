import OMAReductions.R_oeis_a036840_R1
import Mathlib

/-!
For each n ≤ 100 an explicit preperiod N and an even period P with T n (N + P) = T n N are
checked by the kernel. Since the step at index k depends only on the parity of k and the value,
an even P propagates the equality to all k ≥ N.
-/

namespace A036840Bounded

open OMA.S_oeis_a036840

/-- Preperiod witnesses for `n = 1, ..., 100`. -/
private def wN : List ℕ :=
  [0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 3, 0, 1, 1, 0, 1, 1, 1, 3, 1, 1, 3, 3, 1, 3, 1, 3, 0, 3, 1, 0, 1, 3,
    1, 1, 1, 3, 3, 1, 1, 3, 1, 7, 3, 1, 3, 2, 1, 7, 3, 5, 1, 9, 3, 3, 1, 3, 3, 3, 0, 1, 1, 3, 5, 1,
    3, 3, 5, 3, 1, 3, 0, 1, 3, 3, 3, 1, 1, 2, 5, 7, 3, 5, 1, 5, 7, 7, 3, 3, 1, 1, 3, 1, 2, 1, 5, 1,
    7, 1, 3]

/-- Period witnesses for `n = 1, ..., 100`. -/
private def wP : List ℕ :=
  [2, 2, 2, 2, 4, 2, 4, 4, 4, 4, 4, 4, 2, 4, 2, 2, 6, 4, 6, 2, 2, 4, 2, 2, 2, 2, 6, 2, 6, 2, 6, 6, 2,
    6, 6, 2, 4, 6, 6, 6, 6, 2, 4, 2, 6, 2, 6, 6, 4, 2, 4, 6, 4, 6, 6, 6, 4, 6, 6, 6, 4, 6, 4, 4, 4,
    2, 4, 4, 6, 6, 4, 6, 4, 4, 6, 4, 4, 6, 4, 4, 4, 6, 4, 6, 4, 4, 4, 6, 4, 6, 4, 6, 4, 6, 4, 4, 4,
    4, 4, 6]

private theorem step_eq (n P : ℕ) (hP : Even P) (k : ℕ) (h : T n (k + P) = T n k) :
    T n (k + 1 + P) = T n (k + 1) := by
  have e : k + 1 + P = (k + P) + 1 := by omega
  have hpar : Even (k + P) ↔ Even k := by
    rw [Nat.even_add]
    simp [hP]
  rw [e]
  simp only [T, hpar, h]

private theorem periodic (n N P : ℕ) (hP : Even P) (h0 : T n (N + P) = T n N) :
    ∀ k, N ≤ k → T n (k + P) = T n k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h0
  | succ k hk ih => exact step_eq n P hP k ih

set_option maxRecDepth 100000 in
private theorem table : ∀ n : ℕ, n < 101 → 1 ≤ n →
    wP.getD (n - 1) 0 % 2 = 0 ∧ 0 < wP.getD (n - 1) 0 ∧
      T n (wN.getD (n - 1) 0 + wP.getD (n - 1) 0) = T n (wN.getD (n - 1) 0) := by
  decide +kernel

theorem bounded : OMA.R_oeis_a036840_R1.H1 := by
  intro n h1 h100
  obtain ⟨hev, hpos, h0⟩ := table n (by omega) h1
  exact ⟨wN.getD (n - 1) 0, wP.getD (n - 1) 0, hpos,
    periodic n _ _ (Nat.even_iff.mpr hev) h0⟩

end A036840Bounded

theorem OMA.solution : OMA.R_oeis_a036840_R1.H1 := A036840Bounded.bounded
