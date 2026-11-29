import OMAStatements.S_oeis_a335870
import Mathlib

namespace OMA.S_oeis_a335870

theorem T3 : T^[3] 1 = 1 := by decide

theorem T3m (m : ℕ) : T^[3 * m] 1 = 1 := by
  rw [Function.iterate_mul]
  exact Function.iterate_fixed T3 m

/-- Once the trajectory has reached 1 after `j` steps it has period 3, so `k = 3 (j + 1)` works. -/
theorem ex (hC : CollatzConjecture) (n : ℕ) : ∃ k : ℕ, 0 < k ∧ T^[k] n = T^[2 * k] n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, by norm_num, by decide⟩
  · obtain ⟨j, hj⟩ := hC n hn
    have h1 : T^[3 * (j + 1)] n = T^[2 * j + 3] 1 := by
      rw [show 3 * (j + 1) = (2 * j + 3) + j by ring,
        Function.iterate_add_apply T (2 * j + 3) j n, hj]
    have h2 : T^[2 * (3 * (j + 1))] n = T^[2 * j + 3] 1 := by
      rw [show 2 * (3 * (j + 1)) = (2 * j + 3) + (3 * (j + 1) + j) by ring,
        Function.iterate_add_apply T (2 * j + 3) (3 * (j + 1) + j) n,
        Function.iterate_add_apply T (3 * (j + 1)) j n, hj, T3m]
    exact ⟨3 * (j + 1), by omega, h1.trans h2.symm⟩

end OMA.S_oeis_a335870

open OMA.S_oeis_a335870 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335870.main := by
  intro hC n
  have h := ex hC n
  rw [a, dif_pos h]
  have := (Nat.find_spec h).1
  exact_mod_cast this
