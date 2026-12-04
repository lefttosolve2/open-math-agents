import OMAStatements.S_arxiv_2611_23687

open OMA.S_arxiv_2611_23687

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_23687.main := by
  intro A _ _ _ coeff Lneg bracket n parts _ _ hweight f
  letI : Field Coeff := RatFunc.instField CentralField
  have hshift_alg : ∀ (r : CentralField) (p : Polynomial CentralField),
      shiftCoeff r (algebraMap (Polynomial CentralField) Coeff p) =
      algebraMap (Polynomial CentralField) Coeff (Polynomial.taylor r p) := by
    intro r p
    unfold shiftCoeff
    have h := RatFunc.liftAlgHom_apply_div
      ((IsScalarTower.toAlgHom CentralField (Polynomial CentralField) Coeff).comp
        (Polynomial.taylorAlgHom r))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        ((RatFunc.algebraMap_injective CentralField).comp (Polynomial.taylor_injective r)))
      p 1
    simpa [Polynomial.coe_taylorAlgHom] using h
  have hshift_comp : ∀ (r₁ r₂ : CentralField) (g : Coeff),
      shiftCoeff r₁ (shiftCoeff r₂ g) = shiftCoeff (r₁ + r₂) g := by
    intro r₁ r₂ g
    have hg : g = algebraMap (Polynomial CentralField) Coeff g.num /
        algebraMap (Polynomial CentralField) Coeff g.denom := (RatFunc.num_div_denom g).symm
    rw [hg, map_div₀, map_div₀, map_div₀, hshift_alg, hshift_alg, hshift_alg, hshift_alg,
      hshift_alg, hshift_alg, Polynomial.taylor_taylor, Polynomial.taylor_taylor]
  have hshift_zero : ∀ g : Coeff, shiftCoeff 0 g = g := by
    intro g
    have hg : g = algebraMap (Polynomial CentralField) Coeff g.num /
        algebraMap (Polynomial CentralField) Coeff g.denom := (RatFunc.num_div_denom g).symm
    rw [hg, map_div₀, hshift_alg, hshift_alg, Polynomial.taylor_zero']
    rfl
  have hstep : ∀ (m : ℕ) (g : Coeff),
      Lneg m * coeff g = coeff (shiftCoeff (-(m : CentralField)) g) * Lneg m := by
    intro m
    have hX : Lneg m * coeff RatFunc.X =
        coeff (shiftCoeff (-(m : CentralField)) RatFunc.X) * Lneg m := by
      have hshiftX : shiftCoeff (-(m : CentralField)) RatFunc.X =
          RatFunc.X - algebraMap CentralField Coeff (m : CentralField) := by
        have hXeq : (RatFunc.X : Coeff) =
            algebraMap (Polynomial CentralField) Coeff Polynomial.X := rfl
        rw [hXeq, hshift_alg, Polynomial.taylor_X, map_add, ← hXeq, Polynomial.C_neg, map_neg]
        have hC : algebraMap (Polynomial CentralField) Coeff (Polynomial.C (m : CentralField)) =
            algebraMap CentralField Coeff (m : CentralField) := rfl
        rw [hC]
        ring
      rw [hshiftX, map_sub, AlgHom.commutes]
      have hb := bracket m
      calc Lneg m * coeff RatFunc.X
          = coeff RatFunc.X * Lneg m - algebraMap CentralField A (m : CentralField) * Lneg m := by
            rw [← hb]; abel
        _ = (coeff RatFunc.X - algebraMap CentralField A (m : CentralField)) * Lneg m := by
            rw [sub_mul]
    have hpoly : ∀ p : Polynomial CentralField,
        Lneg m * coeff (algebraMap (Polynomial CentralField) Coeff p) =
        coeff (shiftCoeff (-(m : CentralField)) (algebraMap (Polynomial CentralField) Coeff p)) * Lneg m := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, map_add, map_add, map_add, mul_add, add_mul, hp, hq]
      | monomial k c =>
        have hmon : algebraMap (Polynomial CentralField) Coeff (Polynomial.monomial k c) =
            algebraMap CentralField Coeff c * RatFunc.X ^ k := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          rfl
        rw [hmon, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
          AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
        have hcomm_c : Lneg m * algebraMap CentralField A c = algebraMap CentralField A c * Lneg m :=
          (Algebra.commutes c (Lneg m)).symm
        have hpow_X : ∀ t : ℕ, Lneg m * coeff RatFunc.X ^ t =
            coeff (shiftCoeff (-(m : CentralField)) RatFunc.X) ^ t * Lneg m := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
            rw [pow_succ', pow_succ', ← mul_assoc, hX, mul_assoc, ih, ← mul_assoc]
        calc Lneg m * (algebraMap CentralField A c * coeff RatFunc.X ^ k)
            = (Lneg m * algebraMap CentralField A c) * coeff RatFunc.X ^ k := (mul_assoc _ _ _).symm
          _ = algebraMap CentralField A c * (Lneg m * coeff RatFunc.X ^ k) := by rw [hcomm_c, mul_assoc]
          _ = algebraMap CentralField A c *
                (coeff (shiftCoeff (-(m : CentralField)) RatFunc.X) ^ k * Lneg m) := by rw [hpow_X k]
          _ = algebraMap CentralField A c *
                coeff (shiftCoeff (-(m : CentralField)) RatFunc.X) ^ k * Lneg m := (mul_assoc _ _ _).symm
    intro g
    have hg : g = algebraMap (Polynomial CentralField) Coeff g.num /
        algebraMap (Polynomial CentralField) Coeff g.denom := (RatFunc.num_div_denom g).symm
    have hq_ne : algebraMap (Polynomial CentralField) Coeff g.denom ≠ 0 := by
      intro h0
      exact g.denom_ne_zero (RatFunc.algebraMap_injective CentralField (by simpa using h0))
    have hsq_ne : shiftCoeff (-(m : CentralField)) (algebraMap (Polynomial CentralField) Coeff g.denom) ≠ 0 := by
      rw [hshift_alg]
      intro h0
      have h1 : Polynomial.taylor (-(m : CentralField)) g.denom = 0 :=
        RatFunc.algebraMap_injective CentralField (by simpa using h0)
      have h2 : g.denom = 0 := Polynomial.taylor_injective (-(m : CentralField)) (by simpa using h1)
      exact g.denom_ne_zero h2
    have hq_inv : ∀ x : Coeff, x ≠ 0 → coeff x * coeff x⁻¹ = 1 ∧ coeff x⁻¹ * coeff x = 1 := fun x hx =>
      ⟨by rw [← map_mul, mul_inv_cancel₀ hx, map_one],
       by rw [← map_mul, inv_mul_cancel₀ hx, map_one]⟩
    set P : Coeff := algebraMap (Polynomial CentralField) Coeff g.num
    set Q : Coeff := algebraMap (Polynomial CentralField) Coeff g.denom
    set sP : Coeff := shiftCoeff (-(m : CentralField)) P
    set sQ : Coeff := shiftCoeff (-(m : CentralField)) Q
    have hP := hpoly g.num
    have hQ := hpoly g.denom
    have hQinv : Lneg m * coeff Q⁻¹ = coeff sQ⁻¹ * Lneg m := by
      have h1 := (hq_inv Q hq_ne).1
      have h2 := (hq_inv sQ hsq_ne).2
      calc Lneg m * coeff Q⁻¹
          = (coeff sQ⁻¹ * coeff sQ) * (Lneg m * coeff Q⁻¹) := by rw [h2, one_mul]
        _ = coeff sQ⁻¹ * ((coeff sQ * Lneg m) * coeff Q⁻¹) := by simp only [mul_assoc]
        _ = coeff sQ⁻¹ * ((Lneg m * coeff Q) * coeff Q⁻¹) := by rw [← hQ]
        _ = coeff sQ⁻¹ * (Lneg m * (coeff Q * coeff Q⁻¹)) := by simp only [mul_assoc]
        _ = coeff sQ⁻¹ * Lneg m := by rw [h1, mul_one]
    have hsg : shiftCoeff (-(m : CentralField)) g = sP * sQ⁻¹ := by
      rw [hg, div_eq_mul_inv, map_mul, map_inv₀]
    rw [hsg]
    have hcg : coeff g = coeff P * coeff Q⁻¹ := by
      rw [hg, div_eq_mul_inv, map_mul]
    rw [hcg]
    calc Lneg m * (coeff P * coeff Q⁻¹)
        = (Lneg m * coeff P) * coeff Q⁻¹ := (mul_assoc _ _ _).symm
      _ = (coeff sP * Lneg m) * coeff Q⁻¹ := by rw [hP]
      _ = coeff sP * (Lneg m * coeff Q⁻¹) := mul_assoc _ _ _
      _ = coeff sP * (coeff sQ⁻¹ * Lneg m) := by rw [hQinv]
      _ = (coeff sP * coeff sQ⁻¹) * Lneg m := (mul_assoc _ _ _).symm
      _ = coeff (sP * sQ⁻¹) * Lneg m := by rw [← map_mul]
  have hlist : ∀ (l : List ℕ) (g : Coeff),
      (l.reverse.map Lneg).prod * coeff g =
      coeff (shiftCoeff (-(l.sum : CentralField)) g) * (l.reverse.map Lneg).prod := by
    intro l
    induction l with
    | nil =>
      intro g
      simp [hshift_zero]
    | cons a t ih =>
      intro g
      rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, mul_assoc, hstep a g, ← mul_assoc, ih, mul_assoc, hshift_comp]
      congr 2
      simp only [List.sum_cons, Nat.cast_add]
      ring
  rw [← hweight]
  exact hlist parts f
