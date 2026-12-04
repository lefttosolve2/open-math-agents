import OMAStatements.S_mo_87120

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_87120.main := by
  intro p q hp hq hpq
  refine ⟨fun n => ?_, ?_⟩
  · have hcop : IsCoprime ((p ^ n : ℕ) : ℤ) ((q ^ n : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr
        (Nat.Coprime.pow n n ((Nat.coprime_primes hp.out hq.out).mpr hpq))
    obtain ⟨a, b, hab⟩ := hcop
    have hx : ∀ x : ZMod (p ^ n), ((p ^ n : ℕ) : ℤ) • x = 0 := by
      intro x; rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    have hy : ∀ y : ZMod (q ^ n), ((q ^ n : ℕ) : ℤ) • y = 0 := by
      intro y; rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    have key : ∀ (x : ZMod (p ^ n)) (y : ZMod (q ^ n)), x ⊗ₜ[ℤ] y = 0 := by
      intro x y
      have e1 : (a * ((p ^ n : ℕ) : ℤ)) • (x ⊗ₜ[ℤ] y) = 0 := by
        rw [mul_smul, smul_tmul', hx, zero_tmul, smul_zero]
      have e2 : (b * ((q ^ n : ℕ) : ℤ)) • (x ⊗ₜ[ℤ] y) = 0 := by
        rw [mul_smul, ← tmul_smul, hy, tmul_zero, smul_zero]
      calc x ⊗ₜ[ℤ] y = (a * ((p ^ n : ℕ) : ℤ) + b * ((q ^ n : ℕ) : ℤ)) • (x ⊗ₜ[ℤ] y) := by
            rw [hab, one_smul]
        _ = 0 := by rw [add_smul, e1, e2, add_zero]
    refine subsingleton_of_forall_eq 0 fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul x y => exact key x y
    | add s t hs ht => rw [hs, ht, add_zero]
  · let f : ℤ →ₗ[ℤ] ℤ_[p] := (Int.castRingHom ℤ_[p]).toIntAlgHom.toLinearMap
    have hf : Function.Injective f := fun m n h => by
      simpa [f] using h
    have hg := Module.Flat.rTensor_preserves_injective_linearMap (M := ℤ_[q]) f hf
    have h1 : (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ_[q]) ≠ 0 := by
      intro h
      have := congrArg (TensorProduct.lid ℤ ℤ_[q]) h
      simp at this
    refine nontrivial_of_ne ((1 : ℤ_[p]) ⊗ₜ[ℤ] (1 : ℤ_[q])) 0 ?_
    intro h
    apply h1
    apply hg
    rw [LinearMap.rTensor_tmul, map_zero]
    simpa [f] using h
