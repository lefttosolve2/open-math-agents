import OMAReductions.R_oeis_a101183_R1
import Mathlib

open OMA.S_oeis_a101183

private lemma digits_single {n : ℕ} (hn : 0 < n) (hn9 : n < 10) :
    Nat.digits 10 n = [n] :=
  Nat.digits_of_lt 10 n hn.ne' hn9

private lemma f_single {n : ℕ} (hn : 0 < n) (hn9 : n < 10) : f n = 2 * n := by
  unfold f
  rw [digits_single hn hn9]
  simp
  ring

theorem OMA.solution : OMA.R_oeis_a101183_R1.H1 := by
  intro n hn hn9
  refine ⟨1, Nat.succ_pos 0, ?_⟩
  rw [Function.iterate_one, f_single hn hn9]
  exact dvd_mul_left n 2

