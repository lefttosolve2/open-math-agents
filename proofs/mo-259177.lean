import OMAStatements.S_mo_259177

namespace OMA.P_mo_259177

open OMA.S_mo_259177

private lemma bound_with_fd (n : ℕ) (z : ℂ) (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    (S : Finset (Fin n)) (hsum_ne : (∑ i ∈ S, z ^ i.val) ≠ 0)
    [FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ))]
    (hfinrank : Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) = n.totient) :
    1 ≤ ‖∑ i ∈ S, z ^ i.val‖ * (S.card : ℝ) ^ (n.totient - 1) := by
  classical
  let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  let ζ : K := ⟨z, IntermediateField.subset_adjoin ℚ {z} rfl⟩
  have hζ_pow : ζ ^ n = 1 := by
    ext
    simp [ζ, hz.pow_eq_one]
  have hζ_int : IsIntegral ℤ ζ := by
    refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', ?_⟩
    simp [hζ_pow]
  let α : K := ∑ i ∈ S, ζ ^ i.val
  have hα_int : IsIntegral ℤ α := by
    dsimp only [α]
    refine Finset.induction isIntegral_zero (fun i s hi ih => ?_) S
    rw [Finset.sum_insert hi]
    exact (hζ_int.pow i.val).add ih
  have hα_val : (α : ℂ) = ∑ i ∈ S, z ^ i.val := by
    simp [α, ζ]
  have hα_ne : α ≠ 0 := by
    intro h0
    apply hsum_ne
    rw [← hα_val, h0, ZeroMemClass.coe_zero]
  have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ α) := Algebra.isIntegral_norm ℚ hα_int
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnorm_int
  have hnorm_ne : Algebra.norm ℚ α ≠ 0 := by
    rwa [ne_eq, Algebra.norm_eq_zero_iff]
  have hm_ne : m ≠ 0 := by
    intro h0
    apply hnorm_ne
    rw [← hm, h0, map_zero]
  have h1_le_m : (1 : ℝ) ≤ |(m : ℝ)| := by
    have hpos : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
    exact_mod_cast hpos
  have hnorm_prod : (m : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ α := by
    have h1 : algebraMap ℚ ℂ (Algebra.norm ℚ α) = ∏ σ : K →ₐ[ℚ] ℂ, σ α :=
      Algebra.norm_eq_prod_embeddings (K := ℚ) (L := K) (E := ℂ) α
    rw [← hm] at h1
    simpa using h1
  have hnorm_eq : |(m : ℝ)| = ∏ σ : K →ₐ[ℚ] ℂ, ‖σ α‖ := by
    have h := congrArg norm hnorm_prod
    rw [norm_prod] at h
    simpa [Complex.norm_intCast] using h
  let σ₀ : K →ₐ[ℚ] ℂ := K.val
  have hσ₀_apply : σ₀ α = ∑ i ∈ S, z ^ i.val := hα_val
  have hcard_emb : Fintype.card (K →ₐ[ℚ] ℂ) = n.totient := by
    rw [AlgHom.card ℚ K ℂ, hfinrank]
  have hcard_erase : (Finset.univ.erase σ₀).card = n.totient - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ σ₀), Finset.card_univ, hcard_emb]
  have hσ_bound : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ α‖ ≤ (S.card : ℝ) := by
    intro σ
    have hpow1 : (σ ζ) ^ n = 1 := by
      rw [← map_pow, hζ_pow, map_one]
    have hnorm1 : ‖σ ζ‖ = 1 := by
      have hnp : ‖σ ζ‖ ^ n = 1 := by
        rw [← norm_pow, hpow1, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp hnp
    calc ‖σ α‖
        = ‖∑ i ∈ S, (σ ζ) ^ i.val‖ := by simp [α, map_sum, map_pow]
      _ ≤ ∑ i ∈ S, ‖(σ ζ) ^ i.val‖ := norm_sum_le S _
      _ = ∑ _i ∈ S, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_pow, hnorm1, one_pow]
      _ = (S.card : ℝ) := by simp
  have hprod_split : (∏ σ : K →ₐ[ℚ] ℂ, ‖σ α‖) =
      ‖σ₀ α‖ * ∏ σ ∈ Finset.univ.erase σ₀, ‖σ α‖ :=
    (Finset.mul_prod_erase Finset.univ (fun σ : K →ₐ[ℚ] ℂ => ‖σ α‖) (Finset.mem_univ σ₀)).symm
  have hrest_le : (∏ σ ∈ Finset.univ.erase σ₀, ‖σ α‖) ≤ (S.card : ℝ) ^ (n.totient - 1) := by
    calc (∏ σ ∈ Finset.univ.erase σ₀, ‖σ α‖)
        ≤ ∏ _σ ∈ Finset.univ.erase σ₀, (S.card : ℝ) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun σ _ => hσ_bound σ)
      _ = (S.card : ℝ) ^ (Finset.univ.erase σ₀).card := Finset.prod_const _
      _ = (S.card : ℝ) ^ (n.totient - 1) := by rw [hcard_erase]
  calc (1 : ℝ) ≤ |(m : ℝ)| := h1_le_m
    _ = ‖σ₀ α‖ * ∏ σ ∈ Finset.univ.erase σ₀, ‖σ α‖ := by rw [hnorm_eq, hprod_split]
    _ ≤ ‖σ₀ α‖ * (S.card : ℝ) ^ (n.totient - 1) :=
        mul_le_mul_of_nonneg_left hrest_le (norm_nonneg _)
    _ = ‖∑ i ∈ S, z ^ i.val‖ * (S.card : ℝ) ^ (n.totient - 1) := by rw [hσ₀_apply]

private lemma finrank_adjoin_prim (n : ℕ) (z : ℂ) (hn : 0 < n)
    (hz : IsPrimitiveRoot z n) (hz_int : IsIntegral ℚ z) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) = n.totient := by
  have hmin : minpoly ℚ z = Polynomial.cyclotomic n ℚ := by
    refine (minpoly.eq_of_irreducible_of_monic
      (Polynomial.cyclotomic.irreducible_rat hn) ?_ (Polynomial.cyclotomic.monic n ℚ)).symm
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hz.isRoot_cyclotomic hn
  rw [IntermediateField.adjoin.finrank hz_int, hmin, Polynomial.natDegree_cyclotomic]

theorem solution :
    ∀ (n : ℕ) (z : ℂ), 0 < n → IsPrimitiveRoot z n →
      ∀ S : Finset (Fin n), (∑ i ∈ S, z ^ i.val) ≠ 0 →
        1 ≤ ‖∑ i ∈ S, z ^ i.val‖ * (S.card : ℝ) ^ (n.totient - 1) := by
  intro n z hn hz S hsum_ne
  have hz_int : IsIntegral ℚ z := by
    refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', ?_⟩
    simp [hz.pow_eq_one]
  have hfd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) :=
    IntermediateField.adjoin.finiteDimensional hz_int
  have hfinrank : Module.finrank ℚ (IntermediateField.adjoin ℚ ({z} : Set ℂ)) = n.totient :=
    finrank_adjoin_prim n z hn hz hz_int
  exact @bound_with_fd n z hn hz S hsum_ne hfd hfinrank

end OMA.P_mo_259177

theorem OMA.solution : type_of% @OMA.S_mo_259177.main := OMA.P_mo_259177.solution
