import OMAStatements.S_mo_452461
import Mathlib

theorem OMA.key (d : ℕ) (z : ℤ) (h : (d : ℤ) ∣ z ^ 2 + 1) : d % 4 ≠ 3 := by
  have hsq : IsSquare (-1 : ZMod d) := by
    have this : ((z ^ 2 + 1 : ℤ) : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).2 h
    push_cast at this
    exact ⟨(z : ZMod d), by linear_combination -this⟩
  obtain ⟨a, b, rfl⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hsq
  have ha := Nat.mod_lt a (show 4 > 0 by norm_num)
  have hb := Nat.mod_lt b (show 4 > 0 by norm_num)
  rw [Nat.add_mod, Nat.pow_mod, Nat.pow_mod b]
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_452461.main := by
  refine ⟨?_, ⟨3/2, -1, 1/2, by norm_num⟩⟩
  rintro ⟨x, y, z, h⟩
  have huv : (-y) * (y + x ^ 2) = z ^ 2 + 1 := by linear_combination -h
  have hpos : 0 < z ^ 2 + 1 := by positivity
  have hx2 : 0 ≤ x ^ 2 := by positivity
  have hu : 0 < -y := by nlinarith
  have hv : 0 < y + x ^ 2 := by nlinarith
  have k1 := OMA.key (-y).toNat z (by rw [Int.toNat_of_nonneg hu.le]; exact ⟨_, huv.symm⟩)
  have k2 := OMA.key (y + x ^ 2).toNat z (by rw [Int.toNat_of_nonneg hv.le]; exact ⟨-y, by rw [← huv]; ring⟩)
  have k1' : (-y) % 4 ≠ 3 := by omega
  have k2' : (y + x ^ 2) % 4 ≠ 3 := by omega
  have hz : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
    have : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  have hxx : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  have hmod : ((-y) * (y + x ^ 2)) % 4 = (((-y) % 4) * ((y + x ^ 2) % 4)) % 4 := Int.mul_emod _ _ _
  rw [huv] at hmod
  have r1 : 0 ≤ (-y) % 4 ∧ (-y) % 4 < 4 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have r2 : 0 ≤ (y + x ^ 2) % 4 ∧ (y + x ^ 2) % 4 < 4 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  generalize ha : (-y) % 4 = a at *
  generalize hb : (y + x ^ 2) % 4 = b at *
  have hz1 : (z ^ 2 + 1) % 4 = 1 ∨ (z ^ 2 + 1) % 4 = 2 := by omega
  have hab : a + b ≡ x ^ 2 [ZMOD 4] := by
    rw [← ha, ← hb]; exact (Int.ModEq.add (Int.mod_modEq _ _) (Int.mod_modEq _ _)).trans (by ring_nf; rfl)
  have hab' : (a + b) % 4 = x ^ 2 % 4 := hab
  obtain ⟨r1a, r1b⟩ := r1
  obtain ⟨r2a, r2b⟩ := r2
  interval_cases a <;> interval_cases b <;> omega
