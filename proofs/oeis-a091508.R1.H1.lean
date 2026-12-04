import OMAReductions.R_oeis_a091508_R1
import Mathlib

namespace A091508W
open OMA.S_oeis_a091508

def step (j v : ℕ) : ℕ :=
  if Nat.gcd (j + 2) v = 1 then v + (j + 2) else v / Nat.gcd (j + 2) v

lemma b_succ (n j : ℕ) : b n (j + 1) = step j (b n j) := rfl

def walk : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, j, v => v == 1 || walk f (j + 1) (step j v)

lemma walk_spec (n : ℕ) : ∀ f j, walk f j (b n j) = true → ∃ k, b n k = 1 := by
  intro f
  induction f with
  | zero => intro j h; simp [walk] at h
  | succ f ih =>
    intro j h
    simp only [walk, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨j, h⟩
    · rw [← b_succ] at h
      exact ih (j + 1) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma all_ok : (List.range' 1 300).all (fun n => walk 140 0 n) = true := by decide +kernel

end A091508W

theorem OMA.solution : OMA.R_oeis_a091508_R1.H1 := by
  intro n h1 h2
  have := A091508W.all_ok
  rw [List.all_eq_true] at this
  exact A091508W.walk_spec n 140 0 (this n (by rw [List.mem_range'_1]; omega))
