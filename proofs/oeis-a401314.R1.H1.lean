import OMAReductions.R_oeis_a401314_R1
import Mathlib

/-!
A fuel-bounded search follows the orbit of each even start below 2000 until it meets 2; the
kernel evaluates the search for all 1000 starts.
-/

namespace A401314Bounded

private def reach (f : ℕ → ℕ) (t : ℕ) : ℕ → ℕ → Bool
  | 0, n => n == t
  | fuel + 1, n => n == t || reach f t fuel (f n)

private theorem reach_spec (f : ℕ → ℕ) (t fuel n : ℕ) (h : reach f t fuel n = true) :
    ∃ k : ℕ, f^[k] n = t := by
  induction fuel generalizing n with
  | zero => exact ⟨0, by simpa [reach] using h⟩
  | succ fuel ih =>
    simp only [reach, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨k, hk⟩ := ih (f n) h
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

private def chkAll (f g : ℕ → ℕ) (t fuel : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => reach f t fuel (g n) && chkAll f g t fuel n

private theorem chkAll_spec (f g : ℕ → ℕ) (t fuel N : ℕ) (h : chkAll f g t fuel N = true)
    (n : ℕ) (hn : n < N) : ∃ k : ℕ, f^[k] (g n) = t := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [chkAll, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with lt | rfl
    · exact ih h.2 lt
    · exact reach_spec f t fuel _ h.1

private theorem all_ok :
    chkAll OMA.S_oeis_a401314.step (fun n => 2 * n) 2 150 1000 = true := by decide +kernel

end A401314Bounded

theorem OMA.solution : OMA.R_oeis_a401314_R1.H1 := by
  intro n hn
  exact A401314Bounded.chkAll_spec _ _ 2 150 1000 A401314Bounded.all_ok n hn
