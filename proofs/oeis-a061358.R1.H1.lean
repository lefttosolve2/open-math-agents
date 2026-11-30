import OMAReductions.R_oeis_a061358_R1
import Mathlib

/-!
Goldbach for the even numbers 4, 6, ..., 600: the list below records, for each n from 2 to 300,
the least prime q such that 2 * n - q is prime. Each such pair is counted by `a (2 * n)`.
-/

namespace A061358Small

open OMA.S_oeis_a061358

theorem pos_of_pair {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≤ p) (h : p + q = n) :
    0 < a n := by
  unfold a
  refine Finset.card_pos.mpr ⟨(p, q), ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hp, hq, hqp, h⟩

def wit : List ℕ := [
  0, 0, 2, 3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7,
  3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 13,
  11, 13, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3,
  3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 3, 5, 3, 3, 5, 3, 5, 7,
  3, 3, 5, 7, 11, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7,
  19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 7, 29, 11, 3, 3, 5, 3,
  5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 3, 5, 7,
  17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 5, 7,
  13, 11, 13, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7,
  11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5, 7, 47, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17,
  11, 3, 5, 7, 3, 5, 7]

theorem check : ∀ n : ℕ, n ≤ 300 → 1 < n →
    (wit.getD n 0).Prime ∧ (2 * n - wit.getD n 0).Prime ∧ wit.getD n 0 ≤ n := by
  decide +kernel

end A061358Small

theorem OMA.solution : OMA.R_oeis_a061358_R1.H1 := by
  intro n h1 h2
  obtain ⟨hq, hp, hle⟩ := A061358Small.check n h2 h1
  exact A061358Small.pos_of_pair hp hq (by omega) (by omega)
