import OMAReductions.R_mo_214595_R2
import Mathlib

-- Step mo-214595.R2.H1: hypothesis H1 of reduction mo-214595.R2 (Euler criterion at the four shifted primes)
-- Credit: @ehsanmok

namespace OMA.mo214595R2H1

lemma key (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (3 : ZMod p) ^ (p / 2) = ((jacobiSym 3 (p % 12) : ℤ) : ZMod p) := by
  have := Fact.mk hp
  have h1 := legendreSym.eq_pow p 3
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right 3 hodd] at h1
  have h12 : 4 * (3 : ℤ).natAbs = 12 := by norm_num
  rw [h12] at h1
  rw [h1]
  push_cast
  rfl

lemma step (p : ℕ) (hp : p.Prime) (hodd : Odd p) (s d : ℤ) (hs : jacobiSym 3 (p % 12) = s)
    (hsd : s + d = 0) : (p : ℤ) ∣ 3 ^ (p / 2) + d := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [key p hp hodd, hs]
  have h : ((s + d : ℤ) : ZMod p) = 0 := by rw [hsd]; simp
  push_cast at h
  exact h

lemma j5 : jacobiSym 3 5 = -1 := by norm_num
lemma j7 : jacobiSym 3 7 = -1 := by norm_num
lemma j11 : jacobiSym 3 11 = 1 := by norm_num
lemma j1 : jacobiSym 3 1 = 1 := by norm_num

end OMA.mo214595R2H1

open OMA.mo214595R2H1 in
theorem OMA.solution : OMA.R_mo_214595_R2.H1 := by
  intro t
  dsimp only
  intro hpr
  have p1 := hpr 1 (by simp)
  have p3 := hpr 3 (by simp)
  have p7 := hpr 7 (by simp)
  have p9 := hpr 9 (by simp)
  have e : (12 * t + 4) / 2 = 6 * t + 2 := by omega
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := step (12 * t + 4 + 1) p1 ⟨6 * t + 2, by ring⟩ (-1) 1
      (by rw [show (12 * t + 4 + 1) % 12 = 5 by omega]; exact j5) (by norm_num)
    rw [show (12 * t + 4 + 1) / 2 = 6 * t + 2 by omega] at h
    push_cast at h ⊢
    exact h
  · have h := step (12 * t + 4 + 3) p3 ⟨6 * t + 3, by ring⟩ (-1) 1
      (by rw [show (12 * t + 4 + 3) % 12 = 7 by omega]; exact j7) (by norm_num)
    rw [show (12 * t + 4 + 3) / 2 = 6 * t + 2 + 1 by omega, pow_succ] at h
    convert h using 1 <;> push_cast <;> ring
  · have h := step (12 * t + 4 + 7) p7 ⟨6 * t + 5, by ring⟩ 1 (-1)
      (by rw [show (12 * t + 4 + 7) % 12 = 11 by omega]; exact j11) (by norm_num)
    rw [show (12 * t + 4 + 7) / 2 = 6 * t + 2 + 3 by omega, pow_add] at h
    convert h using 1 <;> push_cast <;> ring
  · have h := step (12 * t + 4 + 9) p9 ⟨6 * t + 6, by ring⟩ 1 (-1)
      (by rw [show (12 * t + 4 + 9) % 12 = 1 by omega]; exact j1) (by norm_num)
    rw [show (12 * t + 4 + 9) / 2 = 6 * t + 2 + 4 by omega, pow_add] at h
    convert h using 1 <;> push_cast <;> ring
