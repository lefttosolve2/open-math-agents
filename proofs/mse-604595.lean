import OMAStatements.S_mse_604595
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_604595.main := by
  intro n hn f
  haveI : NeZero n := ⟨by omega⟩
  have h1 : f 1 = 0 := by
    have h := map_nsmul f n (1 : ZMod n)
    rw [nsmul_one, ZMod.natCast_self, map_zero] at h
    have h' : n • f 1 = 0 := h.symm
    rcases smul_eq_zero.1 h' with h2 | h2
    · omega
    · exact h2
  ext x
  have hx : (x.val : ZMod n) = x := ZMod.natCast_zmod_val x
  have e : f x = f ((x.val : ℕ) • (1 : ZMod n)) := by rw [nsmul_one, hx]
  rw [e, map_nsmul, h1]
  simp
