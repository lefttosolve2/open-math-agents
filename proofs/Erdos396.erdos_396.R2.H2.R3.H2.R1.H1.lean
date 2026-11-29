import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H1: higher-scale quotient jumps of n at a prime p
-- with a small last digit are exactly quotient jumps of the cofactor (n - i) / p.
-- Credit: @Salofe

namespace OMA.Helpers

theorem e396pf_div_shift (p m r j : ℕ) (hp : 0 < p) (hr : r < p) :
    (p * m + r) / p ^ (j + 1) = m / p ^ j := by
  rw [pow_succ, mul_comm (p ^ j) p, ← Nat.div_div_eq_div_mul]
  congr 1
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add]

theorem e396pf_jump_iff (p i n : ℕ) (hp : 0 < p) (hi : 2 * i < p) (hin : i ≤ n)
    (hd : p ∣ n - i) :
    ((∃ j : ℕ, 2 ≤ j ∧ 2 * (n / p ^ j) < (2 * n) / p ^ j) ↔
      ∃ j : ℕ, 1 ≤ j ∧ 2 * (((n - i) / p) / p ^ j) < (2 * ((n - i) / p)) / p ^ j) := by
  obtain ⟨m, hm⟩ := hd
  have hmq : (n - i) / p = m := by rw [hm, Nat.mul_div_cancel_left _ hp]
  have hn : n = p * m + i := by omega
  have h2n : 2 * n = p * (2 * m) + 2 * i := by rw [hn]; ring
  have key1 : ∀ j, n / p ^ (j + 1) = m / p ^ j := fun j => by
    rw [hn]; exact e396pf_div_shift p m i j hp (by omega)
  have key2 : ∀ j, (2 * n) / p ^ (j + 1) = (2 * m) / p ^ j := fun j => by
    rw [h2n]; exact e396pf_div_shift p (2 * m) (2 * i) j hp hi
  rw [hmq]
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact ⟨j', by omega, by rw [← key1, ← key2]; exact h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j + 1, by omega, by rw [key1, key2]; exact h⟩

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H1 := by
  intro p i n hp hi hin hd
  exact OMA.Helpers.e396pf_jump_iff p i n hp.pos hi hin hd
-- Re-run after the statement or reduction merged upstream.
