import OMAStatements.S_mo_452461

namespace OMA.X_mo_452461

theorem two_sq (d : ℕ) (z : ℤ) (hd : (d : ℤ) ∣ z ^ 2 + 1) : ∃ a b : ℕ, d = a ^ 2 + b ^ 2 := by
  apply Nat.eq_sq_add_sq_of_isSquare_mod_neg_one
  refine ⟨(z : ZMod d), ?_⟩
  have h : ((z ^ 2 + 1 : ℤ) : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  push_cast at h
  linear_combination -h

theorem key : ∀ a b c d z x : ZMod 4, (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = z ^ 2 + 1 →
    (a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2) = x ^ 2 → False := by decide

theorem no_int : ¬ ∃ x y z : ℤ, y ^ 2 + x ^ 2 * y + z ^ 2 + 1 = 0 := by
  rintro ⟨x, y, z, h⟩
  have huv : (-y) * (x ^ 2 + y) = z ^ 2 + 1 := by linear_combination -h
  have hu : 0 < -y := by nlinarith [sq_nonneg z, sq_nonneg x, sq_nonneg (x ^ 2 + y), sq_nonneg y]
  have hv : 0 < x ^ 2 + y := by nlinarith [sq_nonneg z]
  obtain ⟨a, b, hab⟩ := two_sq (-y).toNat z (by rw [Int.toNat_of_nonneg hu.le]; exact Dvd.intro _ huv)
  obtain ⟨c, d, hcd⟩ := two_sq (x ^ 2 + y).toNat z
    (by rw [Int.toNat_of_nonneg hv.le]; exact Dvd.intro_left _ huv)
  have e1 : -y = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ℤ) hab
    rw [Int.toNat_of_nonneg hu.le] at this; push_cast at this; exact this
  have e2 : x ^ 2 + y = (c : ℤ) ^ 2 + (d : ℤ) ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ℤ) hcd
    rw [Int.toNat_of_nonneg hv.le] at this; push_cast at this; exact this
  have m1 : ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) * ((c : ℤ) ^ 2 + (d : ℤ) ^ 2) = z ^ 2 + 1 := by
    rw [← e1, ← e2]; exact huv
  have m2 : ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) + ((c : ℤ) ^ 2 + (d : ℤ) ^ 2) = x ^ 2 := by
    rw [← e1, ← e2]; ring
  have n1 := congrArg (Int.cast : ℤ → ZMod 4) m1
  have n2 := congrArg (Int.cast : ℤ → ZMod 4) m2
  push_cast at n1 n2
  exact key _ _ _ _ _ _ n1 n2

end OMA.X_mo_452461

theorem OMA.solution : type_of% @OMA.S_mo_452461.main := by
  refine ⟨OMA.X_mo_452461.no_int, 3 / 2, -5 / 8, 1 / 8, by norm_num⟩
