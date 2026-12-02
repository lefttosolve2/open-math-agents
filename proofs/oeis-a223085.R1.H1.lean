import OMAReductions.R_oeis_a223085_R1
import Mathlib

/-!
# oeis-a223085.R1.H1: the first 199 steps from 82 never return to 82

A Boolean walk along the trajectory is evaluated by the kernel.
-/

namespace A223085H1

open OMA.S_oeis_a223085

def walk : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, x => (f x != 82) && walk k (f x)

lemma walk_sound : ∀ k x, walk k x = true → ∀ j, j < k → f^[j + 1] x ≠ 82 := by
  intro k
  induction k with
  | zero => intro x _ j hj; omega
  | succ k ih =>
    intro x h j hj
    simp only [walk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases j with _ | j
    · simpa using h.1
    · rw [Function.iterate_succ_apply]
      exact ih (f x) h.2 j (by omega)

lemma walk_true : walk 199 82 = true := by decide +kernel

end A223085H1

theorem OMA.solution : OMA.R_oeis_a223085_R1.H1 := by
  intro n h200 h2
  unfold OMA.S_oeis_a223085.a
  have e : n - 1 = (n - 2) + 1 := by omega
  rw [e, show 1 - 1 = 0 from rfl, Function.iterate_zero, id]
  exact A223085H1.walk_sound 199 82 A223085H1.walk_true (n - 2) (by omega)
