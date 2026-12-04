import OMAStatements.S_mo_452461
import Mathlib

namespace OMA.P452461

lemma sq_mod4 (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
    simp [Nat.pow_mod, h]

lemma dvd_mod4 (u : ℕ) (z : ℤ) (h : (u : ℤ) ∣ z ^ 2 + 1) : u % 4 ≠ 3 := by
  have h1 : IsSquare (-1 : ZMod u) := by
    refine ⟨(z : ZMod u), ?_⟩
    have h2 : (((z ^ 2 + 1 : ℤ)) : ZMod u) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
    push_cast at h2
    linear_combination -h2
  obtain ⟨x, y, hxy⟩ := (Nat.eq_sq_add_sq_iff_eq_sq_mul (n := u)).2 ⟨1, u, by simp, h1⟩
  have := sq_mod4 x
  have := sq_mod4 y
  omega

end OMA.P452461

theorem OMA.solution : type_of% @OMA.S_mo_452461.main := by
  refine ⟨?_, ⟨3 / 2, -1, 1 / 2, by norm_num⟩⟩
  rintro ⟨x, y, z, h⟩
  have hmul : (-y) * (x ^ 2 + y) = z ^ 2 + 1 := by linear_combination (-1 : ℤ) * h
  have hpos : 0 < (-y) * (x ^ 2 + y) := by rw [hmul]; positivity
  have hsum : (-y) + (x ^ 2 + y) = x ^ 2 := by ring
  have hpp : 0 < -y ∧ 0 < x ^ 2 + y := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with h1 | h1
    · exact h1
    · nlinarith [sq_nonneg x]
  obtain ⟨un, hun⟩ := Int.eq_ofNat_of_zero_le hpp.1.le
  obtain ⟨vn, hvn⟩ := Int.eq_ofNat_of_zero_le hpp.2.le
  rw [hun, hvn] at hmul hsum
  have hz : ((un * vn : ℕ) : ℤ) = ((z.natAbs ^ 2 + 1 : ℕ) : ℤ) := by
    push_cast
    rw [sq_abs]
    exact hmul
  have hx : ((un + vn : ℕ) : ℤ) = ((x.natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [sq_abs]
    exact hsum
  have hz' : un * vn = z.natAbs ^ 2 + 1 := by exact_mod_cast hz
  have hx' : un + vn = x.natAbs ^ 2 := by exact_mod_cast hx
  have hu4 := OMA.P452461.dvd_mod4 un z ⟨(vn : ℤ), hmul.symm⟩
  have hv4 := OMA.P452461.dvd_mod4 vn z ⟨(un : ℤ), by rw [← hmul]; ring⟩
  have h1 := OMA.P452461.sq_mod4 z.natAbs
  have h2 := OMA.P452461.sq_mod4 x.natAbs
  have hm := Nat.mul_mod un vn 4
  rcases (by omega : un % 4 = 0 ∨ un % 4 = 1 ∨ un % 4 = 2) with a | a | a <;>
    rcases (by omega : vn % 4 = 0 ∨ vn % 4 = 1 ∨ vn % 4 = 2) with b | b | b <;>
    simp [a, b] at hm <;> omega
