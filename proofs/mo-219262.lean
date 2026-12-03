import OMAStatements.S_mo_219262

theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ hN hd
  have hgeom : (∑ k ∈ Finset.range N, (ζ ^ d) ^ k) * (ζ ^ d - 1) = (ζ ^ d) ^ N - 1 :=
    geom_sum_mul (ζ ^ d) N
  have hpow : ∀ k : ℕ, ζ ^ (d * k) = (ζ ^ d) ^ k := fun k => pow_mul ζ d k
  simp_rw [hpow]
  have hzero : (ζ ^ d) ^ N - 1 = 0 := by
    rw [← pow_mul, mul_comm d N, pow_mul, hN, one_pow, sub_self]
  rw [hzero] at hgeom
  have hne : ζ ^ d - 1 ≠ 0 := sub_ne_zero.mpr hd
  exact (mul_eq_zero.mp hgeom).resolve_right hne
