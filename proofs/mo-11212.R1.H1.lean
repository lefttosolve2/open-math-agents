import OMAReductions.R_mo_11212_R1

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_11212_R1.H1 := by
  classical
  constructor
  · intro a x y p hp hx hy
    let angle (n : ℕ) : ℝ := Complex.arg (a * x ^ n + y ^ n)
    have hperiod (n : ℕ) : angle n = angle (n % p) := by
      change Complex.arg (a * x ^ n + y ^ n) =
        Complex.arg (a * x ^ (n % p) + y ^ (n % p))
      rw [pow_eq_pow_mod n hx, pow_eq_pow_mod n hy]
    let S := (Finset.range p).filter (fun k => angle k ≠ 0)
    have hmem (n : ℕ) (hn : angle n ≠ 0) : n % p ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hp), hperiod n ▸ hn⟩
    by_cases hS : S.Nonempty
    · obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image S (fun m => |angle m|) hS
      have hk0 : angle k ≠ 0 := (Finset.mem_filter.mp hk).2
      refine ⟨|angle k|, abs_pos.mpr hk0, ?_⟩
      intro n
      change angle n ≠ 0 → |angle k| ≤ |angle n|
      intro hn
      rw [hperiod n]
      exact hmin _ (hmem n hn)
    · refine ⟨1, zero_lt_one, ?_⟩
      intro n
      change angle n ≠ 0 → 1 ≤ |angle n|
      intro hn
      exact (hS ⟨n % p, hmem n hn⟩).elim
  · intro t ht
    let z : ℂ := Complex.I * (t : ℂ) + 1
    change 0 < Complex.arg z ∧ Complex.arg z ≤ t
    have hre : z.re = 1 := by simp [z, Complex.mul_re]
    have him : z.im = t := by simp [z, Complex.mul_im]
    have hnonneg : 0 ≤ Complex.arg z :=
      Complex.arg_nonneg_iff.mpr (by rw [him]; exact ht.le)
    have hpos : 0 < Complex.arg z := by
      refine lt_of_le_of_ne hnonneg ?_
      intro h
      exact ht.ne' (him.symm.trans (Complex.arg_eq_zero_iff.mp h.symm).2)
    have hupper : Complex.arg z < Real.pi / 2 :=
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hre]; exact zero_lt_one))
    refine ⟨hpos, ?_⟩
    calc
      Complex.arg z ≤ Real.tan (Complex.arg z) := Real.le_tan hnonneg hupper
      _ = t := by rw [Complex.tan_arg, hre, him, div_one]
