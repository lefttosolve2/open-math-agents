import OMAReductions.R_oeis_a195901_R1
import Mathlib.Tactic
-- Step oeis-a195901.R1.H1: hypothesis H1 of reduction oeis-a195901.R1
-- Credit: @ehsanmok
-- For each 2 <= n <= 150 an explicit k coprime to n whose partial quotients are all at most 5,
-- checked by decide +kernel.

open OMA.S_oeis_a195901

namespace OMA.Aoeis_a195901H1

/-- Witness `k` for `n = i + 2`. -/
def W : List ℕ := [1, 1, 1, 1, 5, 2, 3, 2, 3, 2, 5, 3, 3, 4, 3, 3, 5, 4, 9, 4, 5, 4, 5, 7, 5, 5, 5, 5, 7, 7, 7, 7, 9, 6, 11, 7, 7, 7, 7, 9, 11, 8, 13, 8, 11, 9, 11, 9, 9, 11, 9, 10, 17, 12, 13, 10, 11, 11, 11, 11, 11, 11, 11, 12, 25, 12, 13, 13, 13, 15, 17, 13, 13, 13, 13, 16, 17, 14, 17, 14, 17, 16, 19, 16, 15, 16, 17, 16, 17, 16, 17, 16, 33, 17, 17, 17, 17, 17, 19, 18, 19, 18, 27, 22, 19, 19, 23, 19, 19, 19, 31, 21, 25, 22, 25, 20, 21, 22, 23, 21, 21, 22, 23, 23, 55, 22, 23, 23, 27, 23, 23, 23, 23, 26, 25, 24, 31, 24, 27, 25, 31, 25, 31, 26, 25, 41, 31, 26, 29]

def good (n k : ℕ) : Bool :=
  Nat.ble 1 k && Nat.blt k n && Nat.gcd k n == 1 && Nat.ble ((quots n k).foldr max 0) 5

theorem check : (List.range 149).all (fun i => good (i + 2) (W.getD i 0)) = true := by
  decide +kernel

end OMA.Aoeis_a195901H1

open OMA.Aoeis_a195901H1 in
theorem OMA.solution : OMA.R_oeis_a195901_R1.H1 := by
  intro n h2 h150
  have h := List.all_eq_true.mp check (n - 2) (List.mem_range.mpr (by omega))
  rw [show n - 2 + 2 = n by omega] at h
  simp only [good, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, hlt⟩, hg⟩, hq⟩ := h
  exact ⟨_, h1, hlt, hg, hq⟩
