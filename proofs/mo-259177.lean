import OMAStatements.S_mo_259177

/-!
# Proof for MathOverflow 259177

Proves the lower bound `1 ≤ ‖∑ i ∈ S, z ^ i.val‖ * (S.card : ℝ) ^ (n.totient - 1)`
for any nonzero sum of distinct `n`-th roots of unity via the cyclotomic field norm
`N_{ℚ(ζ_n)/ℚ}` over all `ℚ`-embeddings into `ℂ`.
-/

/-- Product-of-conjugates norm bound for nonzero sums of `n`-th roots of unity. -/
theorem OMA.solution : type_of% @OMA.S_mo_259177.main := by
  classical
  intro n z hn hz S hS
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have : FiniteDimensional ℚ (CyclotomicField n ℚ) :=
    IsCyclotomicExtension.finiteDimensional {n} ℚ (CyclotomicField n ℚ)
  have : IsGalois ℚ (CyclotomicField n ℚ) :=
    IsCyclotomicExtension.isGalois {n} ℚ (CyclotomicField n ℚ)
  have hirr : Irreducible (Polynomial.cyclotomic n ℚ) := Polynomial.cyclotomic.irreducible_rat hn
  obtain ⟨μ, hμ⟩ := (CyclotomicField.isCyclotomicExtension n ℚ).exists_isPrimitiveRoot
    (Set.mem_singleton n) (NeZero.ne n)
  let e := hμ.embeddingsEquivPrimitiveRoots ℂ hirr
  let φ₀ : CyclotomicField n ℚ →ₐ[ℚ] ℂ := e.symm ⟨z, (mem_primitiveRoots hn).mpr hz⟩
  have hφ₀_μ : φ₀ μ = z := by
    have h1 := hμ.embeddingsEquivPrimitiveRoots_apply_coe ℂ hirr φ₀
    have h2 : (e φ₀ : ℂ) = z := by
      simp [φ₀]
    rw [← h2]
    exact h1.symm
  let α : CyclotomicField n ℚ := ∑ i ∈ S, μ ^ i.val
  have hφ₀_α : φ₀ α = ∑ i ∈ S, z ^ i.val := by
    simp [α, map_sum, map_pow, hφ₀_μ]
  have hα_ne : α ≠ 0 := by
    intro h0
    apply hS
    rw [← hφ₀_α, h0, map_zero]
  have hμ_int : IsIntegral ℤ μ := by
    refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C _ hn.ne', ?_⟩
    simp [hμ.pow_eq_one]
  have hα_int : IsIntegral ℤ α :=
    IsIntegral.sum _ fun i _ => hμ_int.pow i.val
  have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ α) :=
    Algebra.isIntegral_norm ℚ hα_int
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hnorm_int
  have hnorm_ne : Algebra.norm ℚ α ≠ 0 := Algebra.norm_ne_zero_iff.mpr hα_ne
  have hm_ne : m ≠ 0 := by
    intro hm0
    apply hnorm_ne
    rw [← hm, hm0, map_zero]
  have hm_ge : (1 : ℝ) ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ α)‖ := by
    have hcast : algebraMap ℚ ℂ (Algebra.norm ℚ α) = (m : ℂ) := by
      rw [← hm, ← IsScalarTower.algebraMap_apply ℤ ℚ ℂ, eq_intCast]
    rw [hcast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hm_ne
  have hprod : algebraMap ℚ ℂ (Algebra.norm ℚ α) =
      ∏ σ : CyclotomicField n ℚ →ₐ[ℚ] ℂ, σ α :=
    Algebra.norm_eq_prod_embeddings ℚ ℂ α
  rw [hprod, norm_prod] at hm_ge
  rw [← Finset.mul_prod_erase Finset.univ (fun σ : CyclotomicField n ℚ →ₐ[ℚ] ℂ => ‖σ α‖)
    (Finset.mem_univ φ₀)] at hm_ge
  have hcard : (Finset.univ.erase φ₀ : Finset (CyclotomicField n ℚ →ₐ[ℚ] ℂ)).card =
      n.totient - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ φ₀), Finset.card_univ, AlgHom.card,
      IsCyclotomicExtension.finrank (CyclotomicField n ℚ) hirr]
  have hconj : ∀ σ : CyclotomicField n ℚ →ₐ[ℚ] ℂ, ‖σ α‖ ≤ (S.card : ℝ) := by
    intro σ
    have hpow1 : ‖σ μ‖ ^ n = 1 := by
      rw [← norm_pow, ← map_pow, hμ.pow_eq_one, map_one, norm_one]
    have hnorm1 : ‖σ μ‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp hpow1
    calc ‖σ α‖ = ‖∑ i ∈ S, (σ μ) ^ i.val‖ := by simp [α, map_sum, map_pow]
      _ ≤ ∑ i ∈ S, ‖(σ μ) ^ i.val‖ := norm_sum_le _ _
      _ = ∑ _i ∈ S, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_pow, hnorm1, one_pow]
      _ = (S.card : ℝ) := by simp
  have hrest : ∏ σ ∈ Finset.univ.erase φ₀, ‖σ α‖ ≤ (S.card : ℝ) ^ (n.totient - 1) := by
    calc ∏ σ ∈ Finset.univ.erase φ₀, ‖σ α‖
        ≤ ∏ _σ ∈ Finset.univ.erase φ₀, (S.card : ℝ) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun σ _ => hconj σ)
      _ = (S.card : ℝ) ^ (Finset.univ.erase φ₀ : Finset (CyclotomicField n ℚ →ₐ[ℚ] ℂ)).card :=
          Finset.prod_const _
      _ = (S.card : ℝ) ^ (n.totient - 1) := by rw [hcard]
  calc (1 : ℝ) ≤ ‖φ₀ α‖ * ∏ σ ∈ Finset.univ.erase φ₀, ‖σ α‖ := hm_ge
    _ ≤ ‖φ₀ α‖ * (S.card : ℝ) ^ (n.totient - 1) :=
        mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
    _ = ‖∑ i ∈ S, z ^ i.val‖ * (S.card : ℝ) ^ (n.totient - 1) := by rw [hφ₀_α]
