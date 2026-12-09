import OMAStatements.S_mo_251258
-- Credit: @lennyRug

theorem OMA.solution : type_of% @OMA.S_mo_251258.main := by
  intro p _ hp5
  have hp : p.Prime := Fact.out
  have h2 := hp.two_le
  have hinj : Function.Injective (fun x : ZMod p => x ^ 5) := by
    intro x y hxy
    simp only at hxy
    by_cases hy : y = 0
    · subst hy
      rw [zero_pow (by norm_num)] at hxy
      exact (pow_eq_zero_iff (by norm_num)).mp hxy
    · have hu5 : (x / y) ^ 5 = 1 := by rw [div_pow, hxy, div_self (pow_ne_zero _ hy)]
      have hx : x ≠ 0 := by
        rintro rfl
        rw [zero_pow (by norm_num)] at hxy
        exact hy ((pow_eq_zero_iff (by norm_num)).mp hxy.symm)
      have hup : (x / y) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one (div_ne_zero hx hy)
      have hg := pow_gcd_eq_one.mpr ⟨hu5, hup⟩
      have hcop : Nat.gcd 5 (p - 1) = 1 := by
        apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr
        omega
      rw [hcop, pow_one] at hg
      exact (div_eq_one_iff_eq hy).mp hg
  let g : ZMod p ≃ ZMod p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  have hg : ∀ x, g x = x ^ 5 := fun x => rfl
  let e : {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 5 - 1} ≃ ZMod p :=
    { toFun := fun q => q.1.2
      invFun := fun y => ⟨(g.symm (y ^ 2 + 1), y), by
        show y ^ 2 = (g.symm (y ^ 2 + 1)) ^ 5 - 1
        rw [← hg, Equiv.apply_symm_apply]; ring⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, hq⟩
        apply Subtype.ext
        apply Prod.ext
        · show g.symm (b ^ 2 + 1) = a
          rw [Equiv.symm_apply_eq, hg]
          simp only at hq
          rw [hq]; ring
        · rfl
      right_inv := fun y => rfl }
  rw [Fintype.card_congr e, ZMod.card]
