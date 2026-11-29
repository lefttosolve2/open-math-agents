import OMAReductions.R_mo_214595_R1_H2_R1
import Mathlib

/-! Periodic divisibility certificates for the twenty classes specified in the merged
reduction mo-214595.R1.H2.R1 (PR 86214). Each row checks a repeated-squaring
orbit at the initial index and again one period later, then propagates by induction. -/

namespace OMA.Mo214595Certificates

def residue (p : ℕ) : ℕ → ℕ
  | 0 => 10 % p
  | n + 1 => residue p n ^ 2 % p

lemma residue_eq (p r : ℕ) : residue p r = 10 ^ 2 ^ r % p := by
  induction r with
  | zero => simp [residue]
  | succ r ih =>
    rw [residue, ih, pow_succ (2 : ℕ), pow_mul, ← Nat.pow_mod]

lemma propagate (p a b : ℕ) (h : residue p a = residue p b) (n : ℕ) :
    residue p (a + n) = residue p (b + n) := by
  induction n with
  | zero => simpa using h
  | succ n ih => exact congrArg (fun u => u ^ 2 % p) ih

lemma repeat_cycle (p a m : ℕ) (h : residue p (a + m) = residue p a) (n : ℕ) :
    residue p (a + m * n) = residue p a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, propagate _ _ _ ih m, h]

lemma exclude (r m a p k : ℕ) (hr : 512 ≤ r) (ha : a ≤ r) (hp : 2 ≤ p)
    (hbound : p < 10 ^ 8) (hmod : a ≡ r [MOD m]) (hk : k ∈ ({1, 3, 7, 9} : Finset ℕ))
    (hcycle : residue p (a + m) = residue p a) (hzero : (residue p a + k) % p = 0) :
    ∃ k ∈ ({1, 3, 7, 9} : Finset ℕ), ¬ (10 ^ 2 ^ r + k).Prime := by
  obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' ha).mp hmod
  have he : residue p r = residue p a := by
    rw [show r = a + m * n by omega]
    exact repeat_cycle p a m hcycle n
  refine ⟨k, hk, Nat.not_prime_of_dvd_of_lt ?_ hp ?_⟩
  · apply Nat.dvd_of_mod_eq_zero
    simpa only [Nat.add_mod, ← residue_eq, he, Nat.mod_mod] using hzero
  · have hh : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    have hb : 10 ^ 8 ≤ 10 ^ 2 ^ r := Nat.pow_le_pow_right (by decide) hh
    omega

end OMA.Mo214595Certificates

open OMA.Mo214595Certificates

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_mo_214595_R1_H2_R1.H1 := by
  intro r hr h
  simp only [List.any_cons, List.any_nil, Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true,
    or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact exclude r 10 15 23 7 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 8 17 103 3 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 36 39 149 9 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 54 21 163 3 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 21 18 197 7 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 180 159 1087 3 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 54 57 1297 3 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 140 41 4261 3 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 135 54 4337 7 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 84 33 5717 9 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 36 33 6571 3 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 420 129 10973 7 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 45 39 17669 7 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 420 297 22153 9 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 105 66 36457 9 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 540 369 38953 3 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 84 63 76441 9 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 378 141 245593 3 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 504 405 781999 7 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
  · exact exclude r 140 47 799801 7 hr (by omega) (by decide) (by decide) h.symm (by decide) (by decide) (by decide)
