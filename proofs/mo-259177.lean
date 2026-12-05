import OMAStatements.S_mo_259177

open Polynomial IntermediateField

private theorem integral_of_unity {R : Type*} [CommRing R]
    {S : Type*} [CommRing S] [Algebra R S] {x : S} {n : ℕ}
    (hn : n ≠ 0) (hx : x ^ n = 1) : IsIntegral R x := by
  refine ⟨X ^ n - C 1, monic_X_pow_sub_C 1 hn, ?_⟩
  simp [hx]

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_259177.main := by
  classical
  intro n z hn hz S hS
  let : NeZero n := ⟨hn.ne'⟩
  have hzQ : IsIntegral ℚ z := integral_of_unity hn.ne' hz.pow_eq_one
  let K := ℚ⟮z⟯
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hzQ
  let x : K := AdjoinSimple.gen ℚ z
  let σ : K →ₐ[ℚ] ℂ := K.val
  have hx : x ^ n = 1 := by
    apply σ.injective
    rw [map_pow, map_one]
    exact hz.pow_eq_one
  let a : K := ∑ i ∈ S, x ^ i.val
  have hσ : σ a = ∑ i ∈ S, z ^ i.val := by
    simp only [a, map_sum, map_pow]
    rfl
  have ha : a ≠ 0 := by
    intro h
    apply hS
    rw [← hσ, h, map_zero]
  have hzi : IsIntegral ℤ x := integral_of_unity hn.ne' hx
  have hIn : IsIntegral ℤ a := IsIntegral.sum _ fun i _ => hzi.pow _
  obtain ⟨m, hm⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ)).mp
    (Algebra.isIntegral_norm ℚ hIn)
  have hm0 : m ≠ 0 := by
    intro h
    have hne : Algebra.norm ℚ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
    apply hne
    rw [← hm, h, map_zero]
  have hmi : 1 ≤ ‖(m : ℂ)‖ := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |m| by have := abs_pos.mpr hm0; omega)
  have hprod : (m : ℂ) = ∏ f : K →ₐ[ℚ] ℂ, f a := by
    rw [← Algebra.norm_eq_prod_embeddings ℚ ℂ a, ← hm]
    simp
  have hcard : Fintype.card (K →ₐ[ℚ] ℂ) = n.totient := by
    rw [AlgHom.card, IntermediateField.adjoin.finrank hzQ,
      ← hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hn),
      natDegree_cyclotomic]
  have hterm (f : K →ₐ[ℚ] ℂ) : ‖f a‖ ≤ S.card := by
    have hnorm : ‖f x‖ = 1 := by
      apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
      rw [← norm_pow, ← map_pow, hx, map_one, norm_one]
    simp only [a, map_sum, map_pow]
    exact (norm_sum_le _ _).trans (by simp [norm_pow, hnorm])
  calc
    1 ≤ ‖(m : ℂ)‖ := hmi
    _ = ‖σ a‖ * ∏ f ∈ Finset.univ.erase σ, ‖f a‖ := by
      rw [hprod, Complex.norm_prod]
      exact (Finset.mul_prod_erase Finset.univ (fun f : K →ₐ[ℚ] ℂ => ‖f a‖)
        (Finset.mem_univ σ)).symm
    _ ≤ ‖∑ i ∈ S, z ^ i.val‖ * (S.card : ℝ) ^ (n.totient - 1) := by
      rw [hσ, ← hcard, ← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ σ)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa using Finset.prod_le_prod (fun f (_ : f ∈ Finset.univ.erase σ) => norm_nonneg (f a))
        (fun f _ => hterm f)
