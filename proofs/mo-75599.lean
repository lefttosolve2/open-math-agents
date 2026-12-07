import OMAStatements.S_mo_75599

/-!
# Representability of the descended Hom sheaf by the additive group `G_a` (MO 75599)

Proves `OMA.S_mo_75599.main`: for any commutative `ℚ`-algebra `R` and any additive map
`f : ℤ →+ QuadraticAlgebra R (-1) 0` satisfying `star (f n) = f (-n)`, evaluating at `1` and `-1`
gives `f 1 + star (f 1) = f 0 = 0`, so `2 * (f 1).re = 0`, hence `(f 1).re = 0` since `2` is
invertible in `R`. Thus `f` is uniquely determined by `(f 1).im ∈ R`, giving an additive
equivalence `sections R ≃+ R` natural in `ℚ`-algebra homomorphisms `φ : R →ₐ[ℚ] S`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_75599.main := by
  constructor
  · intro R _ _
    let toFun : OMA.S_mo_75599.sections R → R := fun f => (f.1 1).im
    let invFun : R → OMA.S_mo_75599.sections R := fun r =>
      ⟨{ toFun := fun n => ⟨0, (n : R) * r⟩
         map_zero' := by ext <;> simp
         map_add' := fun m n => by ext <;> simp [add_mul] },
       by
         intro n
         ext <;> simp⟩
    have left_inv : Function.LeftInverse invFun toFun := by
      intro f
      apply Subtype.ext
      refine AddMonoidHom.ext fun n => ?_
      have hre2 : (2 : R) * (f.1 1).re = 0 := by
        have hsum : f.1 1 + f.1 (-1) = 0 := by
          rw [← map_add]
          simp
        have hstar : f.1 (-1) = star (f.1 1) := (f.2 1).symm
        rw [hstar] at hsum
        have hre := congrArg QuadraticAlgebra.re hsum
        simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_star,
          QuadraticAlgebra.re_zero, zero_mul, add_zero] at hre
        simpa [two_mul] using hre
      have hre0 : (f.1 1).re = 0 := by
        have h := congrArg (fun x => algebraMap ℚ R 2⁻¹ * x) hre2
        have h2 : algebraMap ℚ R (2⁻¹ : ℚ) * (2 : R) = 1 := by
          have h2eq : (2 : R) = algebraMap ℚ R (2 : ℚ) := by
            rw [show (2 : ℚ) = 1 + 1 by norm_num, map_add, map_one, one_add_one_eq_two]
          rw [h2eq, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
        rwa [← mul_assoc, h2, one_mul, mul_zero] at h
      have hf1 : f.1 1 = ⟨0, (f.1 1).im⟩ := by
        ext
        · exact hre0
        · rfl
      have hfn : ∀ m : ℕ, f.1 (m : ℤ) = ⟨0, ((m : ℤ) : R) * (f.1 1).im⟩ := by
        intro m
        induction m with
        | zero => ext <;> simp
        | succ m ih =>
            have hstep : f.1 ((m + 1 : ℕ) : ℤ) = f.1 (m : ℤ) + f.1 1 := by
              rw [Nat.cast_succ, map_add]
            rw [hstep, ih, hf1]
            ext <;> simp [add_mul]
      cases n with
      | ofNat m =>
          change (invFun (toFun f)).1 (m : ℤ) = f.1 (m : ℤ)
          rw [hfn m]
          ext <;> simp [invFun, toFun]
      | negSucc m =>
          have hneg : f.1 (Int.negSucc m) = star (f.1 ((m + 1 : ℕ) : ℤ)) := by
            simpa [Int.negSucc_eq] using (f.2 (m + 1)).symm
          rw [hneg, hfn (m + 1)]
          ext <;> simp [invFun, toFun, Int.negSucc_eq] <;> ring
    have right_inv : Function.RightInverse invFun toFun := by
      intro r
      simp [invFun, toFun]
    refine ⟨{
      toFun := toFun
      invFun := invFun
      left_inv := left_inv
      right_inv := right_inv
      map_add' := fun f g => rfl }, fun _ => rfl⟩
  · intro R S _ _ _ _ φ f
    rfl
