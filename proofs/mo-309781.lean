import OMAStatements.S_mo_309781

theorem OMA.solution : type_of% @OMA.S_mo_309781.main := by
  intro N hN φ
  have hform : ∀ (α : MulAut (Multiplicative ℤ)) (n : ℤ),
      α (Multiplicative.ofAdd n) =
        Multiplicative.ofAdd (n * Multiplicative.toAdd (α (Multiplicative.ofAdd 1))) := by
    intro α n
    have e : Multiplicative.ofAdd n = (Multiplicative.ofAdd (1 : ℤ)) ^ n := by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    rw [e, map_zpow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul]
  have hsq : ∀ α : MulAut (Multiplicative ℤ), α * α = 1 := by
    intro α
    set m := Multiplicative.toAdd (α (Multiplicative.ofAdd 1)) with hm
    obtain ⟨x, hx⟩ := α.surjective (Multiplicative.ofAdd 1)
    have hx' := hform α (Multiplicative.toAdd x)
    rw [ofAdd_toAdd, hx] at hx'
    have h1 : m * Multiplicative.toAdd x = 1 := by
      have := congrArg Multiplicative.toAdd hx'
      simpa using this.symm
    have hm1 : m * m = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
    apply MulEquiv.ext
    intro y
    rw [MulAut.mul_apply, MulAut.one_apply, ← ofAdd_toAdd y, hform α, hform α, ← hm]
    congr 1
    rw [mul_assoc, hm1, mul_one]
  apply MonoidHom.ext
  intro x
  have hxN : x ^ N = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hpowN : (φ x) ^ N = 1 := by rw [← map_pow, hxN, map_one]
  have h2 : (φ x) ^ 2 = 1 := by rw [sq]; exact hsq _
  obtain ⟨k, rfl⟩ := hN
  rw [pow_succ, pow_mul, h2, one_pow, one_mul] at hpowN
  rw [hpowN, MonoidHom.one_apply]
