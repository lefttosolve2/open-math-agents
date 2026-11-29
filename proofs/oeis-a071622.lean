import OMAStatements.S_oeis_a071622
import Mathlib.Tactic.Ring

namespace OMA.L0

open OMA.S_oeis_a071622

-- Original refutation by @KoaOkano. The L7 here splits into three dyadic blocks.
private def L1 (start : ℕ) : ℕ → ℤ
  | 0 => contribution (start + 1)
  | d + 1 => L1 start d + L1 (start + 2 ^ d) d

private theorem L2 (start d : ℕ) : a (start + 2 ^ d) = a start + L1 start d := by
  induction d generalizing start with
  | zero => simp [L1, a]
  | succ d ih =>
    rw [show start + 2 ^ (d + 1) = start + 2 ^ d + 2 ^ d by ring,
      ih (start + 2 ^ d), ih start, L1, add_assoc]

private theorem L3 (d e f : ℕ) :
    a (2 ^ d + 2 ^ e + 2 ^ f) = L1 0 d + L1 (2 ^ d) e + L1 (2 ^ d + 2 ^ e) f := by
  rw [L2 (2 ^ d + 2 ^ e) f, L2 (2 ^ d) e]
  rw [show a (2 ^ d) = L1 0 d by simpa [a] using L2 0 d]

set_option maxHeartbeats 4000000 in
private theorem L4 : L1 0 13 = 114 := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem L5 : L1 (2 ^ 13) 13 = 42 := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem L6 : L1 (2 ^ 13 + 2 ^ 13) 12 = -204 := by decide +kernel

theorem L7 : a 20480 = -48 := (L3 13 13 12).trans (by simp only [L4, L5, L6]; decide)

end OMA.L0

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a071622.main) := by
  intro h
  have hb := h 20480 (by decide)
  rw [OMA.L0.L7] at hb
  exact (not_lt_of_ge (sq_nonneg _)) (hb.trans_le (by norm_num))
