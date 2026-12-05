import OMAStatements.S_mo_471139
import Mathlib

-- Counterexample: m = 0, q = 1, s = 1, g = 1, t = 0.
-- The left side is a(3) = 1 and the right side is 2 * a(2) + a(1) = 7.

theorem OMA.ce3 : OMA.S_mo_471139.countExcedance 3 = 1 := by decide +kernel

theorem OMA.ce2 : OMA.S_mo_471139.countExcedance 2 = 3 := by decide +kernel

theorem OMA.ce1 : OMA.S_mo_471139.countExcedance 1 = 1 := by decide +kernel

theorem OMA.w111 : OMA.S_mo_471139.weight 1 1 1 = 0 := by
  simp [OMA.S_mo_471139.weight]

theorem OMA.w110 : OMA.S_mo_471139.weight 1 1 0 = 1 := by
  simp [OMA.S_mo_471139.weight]

theorem OMA.w200 : OMA.S_mo_471139.weight 2 0 0 = 1 := by
  simp [OMA.S_mo_471139.weight]

theorem OMA.blk110 : OMA.S_mo_471139.block 1 1 0 = 2 := by
  simp [OMA.S_mo_471139.block]

theorem OMA.blk000 : OMA.S_mo_471139.block 0 0 0 = 0 := by
  simp [OMA.S_mo_471139.block]

theorem OMA.blk100 : OMA.S_mo_471139.block 1 0 0 = 1 := by
  simp [OMA.S_mo_471139.block]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471139.main) := by
  intro h
  have h1 := h 0 1 1 1 0 (by norm_num) (by norm_num)
  have e1 : OMA.S_mo_471139.shifted 0 1 (OMA.S_mo_471139.block 1 1 0) = 1 := by
    rw [OMA.blk110]
    simp [OMA.S_mo_471139.shifted, OMA.ce3]
  have e2 : OMA.S_mo_471139.proposal 1 1 0 0 1 = 7 := by
    simp [OMA.S_mo_471139.proposal, OMA.S_mo_471139.rowSum, OMA.S_mo_471139.coefficient,
      OMA.S_mo_471139.shifted, Finset.sum_range_succ, OMA.blk000, OMA.blk100,
      OMA.ce1, OMA.ce2, OMA.w111, OMA.w110, OMA.w200]
    norm_num
  rw [e1, e2] at h1
  norm_num at h1
