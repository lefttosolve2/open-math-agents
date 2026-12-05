import OMAStatements.S_oeis_a181123

/-!
# A181123: a difference of two positive cubes can be a square but never a cube

Both parts are known results; the statement is the remark in the OEIS entry.
* Square: 8^3 - 7^3 = 169 = 13^2.
* Cube: if x^3 - y^3 = z^3 with 0 < y and 0 < z, then y^3 + z^3 = x^3 with y, z, x nonzero,
  which Fermat's Last Theorem for exponent 3 excludes (Mathlib's `fermatLastTheoremThree`).
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a181123.main := by
  refine ⟨⟨13, by norm_num, 8, 7, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rintro z hz ⟨x, y, hy, hyx, h⟩
  have hlt : y ^ 3 < x ^ 3 := by
    by_contra hc
    have : x ^ 3 - y ^ 3 = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hc)
    rw [this] at h
    exact (pow_pos hz 3).ne h
  have heq : y ^ 3 + z ^ 3 = x ^ 3 := by omega
  exact fermatLastTheoremThree y z x hy.ne' hz.ne' (by rintro rfl; simp at hlt) heq
