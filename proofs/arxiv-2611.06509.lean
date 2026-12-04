import OMAStatements.S_arxiv_2611_06509

-- Problem: arxiv-2611.06509
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_06509.main := by
  intro K _ a b x ha hb hx u q c
  have hu0 : u ≠ 0 := RatFunc.X_ne_zero
  have h1 : ∀ r : K, (1 + u * RatFunc.C r) ≠ 0 := by
    intro r h
    have hp : (1 + Polynomial.X * Polynomial.C r : Polynomial K) ≠ 0 := by
      intro h0
      have h00 := congrArg (Polynomial.eval 0) h0
      simp at h00
    apply hp
    apply RatFunc.algebraMap_injective K
    rw [map_zero, map_add, map_one, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    exact h
  have h2 : ∀ r : K, (u + RatFunc.C r) ≠ 0 := by
    intro r h
    apply Polynomial.X_add_C_ne_zero r
    apply RatFunc.algebraMap_injective K
    rw [map_zero, map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    exact h
  have hpf : ∀ r : RatFunc K, OMA.S_arxiv_2611_06509.pairFactor u⁻¹ r = OMA.S_arxiv_2611_06509.pairFactor u r := by
    intro r
    simp only [OMA.S_arxiv_2611_06509.pairFactor, inv_inv]
    ring
  have hterm : ∀ r : K, r ≠ 0 →
      (OMA.S_arxiv_2611_06509.pairFactor u (RatFunc.C r))⁻¹ * algebraMap (Polynomial K) (RatFunc K) (OMA.S_arxiv_2611_06509.regularPair r) =
        u * RatFunc.C r⁻¹ := by
    intro r hr
    have e : algebraMap (Polynomial K) (RatFunc K) (OMA.S_arxiv_2611_06509.regularPair r) =
        (1 + u * RatFunc.C r) * (1 + u * RatFunc.C r⁻¹) := by
      simp only [OMA.S_arxiv_2611_06509.regularPair, map_mul, map_add, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rfl
    rw [e]
    unfold OMA.S_arxiv_2611_06509.pairFactor
    have hCr : (RatFunc.C r : RatFunc K) ≠ 0 := (map_ne_zero _).2 hr
    have hC : (RatFunc.C r⁻¹ : RatFunc K) = (RatFunc.C r)⁻¹ := map_inv₀ _ _
    rw [hC]
    have h1' := h1 r
    have h3 := h2 r
    have h2' : (1 + u⁻¹ * RatFunc.C r) ≠ 0 := by
      have e2 : 1 + u⁻¹ * RatFunc.C r = (u + RatFunc.C r) / u := by
        field_simp
      rw [e2]
      exact div_ne_zero h3 hu0
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [OMA.S_arxiv_2611_06509.coefficient, hpf]
  · show (OMA.S_arxiv_2611_06509.regularDenominator a b x).eval 0 = 1
    simp [OMA.S_arxiv_2611_06509.regularDenominator, OMA.S_arxiv_2611_06509.regularPair, Polynomial.eval_prod]
  · exact div_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 (fun i _ => hx i)))
      (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
  · show OMA.S_arxiv_2611_06509.coefficient a b x u * algebraMap (Polynomial K) (RatFunc K) (OMA.S_arxiv_2611_06509.regularDenominator a b x) =
      RatFunc.C ((∏ i, x i) ^ 2 / (a ^ 4 * b ^ 4)) * u ^ 8
    unfold OMA.S_arxiv_2611_06509.coefficient OMA.S_arxiv_2611_06509.regularDenominator
    rw [map_prod, ← Finset.prod_mul_distrib]
    have hi : ∀ i : Fin 4, (OMA.S_arxiv_2611_06509.pairFactor u (RatFunc.C (a / x i)) *
        OMA.S_arxiv_2611_06509.pairFactor u (RatFunc.C (b / x i)))⁻¹ *
        algebraMap (Polynomial K) (RatFunc K) (OMA.S_arxiv_2611_06509.regularPair (a / x i) * OMA.S_arxiv_2611_06509.regularPair (b / x i)) =
        u ^ 2 * RatFunc.C (x i ^ 2 / (a * b)) := by
      intro i
      have ea := hterm (a / x i) (div_ne_zero ha (hx i))
      have eb := hterm (b / x i) (div_ne_zero hb (hx i))
      rw [map_mul, mul_inv, mul_mul_mul_comm, ea, eb, mul_mul_mul_comm, ← map_mul, ← pow_two]
      congr 2
      have hxi := hx i
      field_simp
    rw [Finset.prod_congr rfl (fun i _ => hi i), Finset.prod_mul_distrib, Finset.prod_const,
      ← map_prod]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [mul_comm]
    congr 1
    · congr 1
      rw [Fin.prod_univ_four, Fin.prod_univ_four]
      have hx0 := hx 0
      have hx1 := hx 1
      have hx2 := hx 2
      have hx3 := hx 3
      field_simp
    · ring
