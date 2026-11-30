import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R2.H3.R3.H1: the 3-divisibility dichotomy for one plus a power.
-- Credit: @amarkowski999

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R3.H1 := by
  intro p e
  constructor
  · rintro ⟨hmod, hodd⟩
    have hp3 : (p : ZMod 3) = -1 := by
      have hval : ((p % 3 : ℕ) : ZMod 3) = p := ZMod.natCast_mod p 3
      rw [← hval, hmod]
      norm_num
    have hzero : (((1 + p ^ e : ℕ)) : ZMod 3) = 0 := by
      push_cast
      rw [hp3, hodd.neg_one_pow]
      norm_num
    exact (ZMod.natCast_zmod_eq_zero_iff_dvd (1 + p ^ e) 3).mp hzero
  · rintro (hmod | ⟨hmod, heven⟩) hdvd
    · have hp1 : (p : ZMod 3) = 1 := by
        have hval : ((p % 3 : ℕ) : ZMod 3) = p := ZMod.natCast_mod p 3
        rw [← hval, hmod]
        norm_num
      have hzero : (((1 + p ^ e : ℕ)) : ZMod 3) = 0 :=
        (ZMod.natCast_zmod_eq_zero_iff_dvd (1 + p ^ e) 3).mpr hdvd
      push_cast at hzero
      rw [hp1, one_pow] at hzero
      norm_num at hzero
    · have hp3 : (p : ZMod 3) = -1 := by
        have hval : ((p % 3 : ℕ) : ZMod 3) = p := ZMod.natCast_mod p 3
        rw [← hval, hmod]
        norm_num
      have hzero : (((1 + p ^ e : ℕ)) : ZMod 3) = 0 :=
        (ZMod.natCast_zmod_eq_zero_iff_dvd (1 + p ^ e) 3).mpr hdvd
      push_cast at hzero
      rw [hp3, heven.neg_one_pow] at hzero
      norm_num at hzero
