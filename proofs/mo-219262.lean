import OMAStatements.S_mo_219262

namespace OMA.P_mo_219262

theorem solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ hN hd
  have hpow : ∀ k : ℕ, ζ ^ (d * k) = (ζ ^ d) ^ k := fun k => pow_mul ζ d k
  simp_rw [hpow]
  have hgeom := geom_sum_mul (ζ ^ d) N
  have hNd : (ζ ^ d) ^ N = 1 := by
    rw [← pow_mul, mul_comm d N, pow_mul, hN, one_pow]
  rw [hNd, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hd)

end OMA.P_mo_219262

theorem OMA.solution : type_of% @OMA.S_mo_219262.main :=
  OMA.P_mo_219262.solution
