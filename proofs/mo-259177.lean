import OMAStatements.S_mo_259177

namespace OMA.X_mo_259177

open scoped IntermediateField

theorem solve : type_of% @OMA.S_mo_259177.main := by
  classical
  intro n z hn hz S hS
  let : NeZero n := ⟨hn.ne'⟩
  let K := ℚ⟮z⟯
  let e : K →ₐ[ℚ] ℂ := K.val
  let ζ : K := IntermediateField.AdjoinSimple.gen ℚ z
  have heζ : e ζ = z := rfl
  have hζ : IsPrimitiveRoot ζ n :=
    (show IsPrimitiveRoot (e ζ) n by rwa [heζ]).of_map_of_injective e.injective
  have hzi : IsIntegral ℚ z := (hz.isIntegral hn).tower_top
  have : FiniteDimensional ℚ K := (IntermediateField.adjoin.powerBasis hzi).finite
  let a : K := ∑ i ∈ S, ζ ^ i.val
  have hea : e a = ∑ i ∈ S, z ^ i.val := by simp [a, map_sum, heζ]
  have ha : a ≠ 0 := by
    intro h
    apply hS
    rw [← hea, h, map_zero]
  have hai : IsIntegral ℤ a :=
    IsIntegral.sum _ fun i _ => (hζ.isIntegral hn).pow _
  have hnz : Algebra.norm ℚ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (Algebra.isIntegral_norm ℚ hai)
  have hm0 : m ≠ 0 := by
    intro h
    apply hnz
    rw [← hm, h, map_zero]
  have hnorm : 1 ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ a)‖ := by
    rw [← hm, ← IsScalarTower.algebraMap_apply]
    change 1 ≤ ‖(m : ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hm0
  have hcard : Fintype.card (K →ₐ[ℚ] ℂ) = n.totient := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (ℚ⟮z⟯ →ₐ[ℚ] ℂ) = _
    calc
      _ = (minpoly ℚ z).natDegree :=
        IntermediateField.card_algHom_adjoin_integral (K := ℂ) ℚ hzi
          (minpoly.irreducible hzi).separable (IsAlgClosed.splits _)
      _ = _ := by
        rw [← hz.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hn),
          Polynomial.natDegree_cyclotomic]
  have hbound (φ : K →ₐ[ℚ] ℂ) : ‖φ a‖ ≤ (S.card : ℝ) := by
    have hφζ : IsPrimitiveRoot (φ ζ) n := hζ.map_of_injective φ.injective
    rw [show φ a = ∑ i ∈ S, φ ζ ^ i.val by simp [a, map_sum]]
    exact (norm_sum_le _ _).trans (by simp [norm_pow, hφζ.norm'_eq_one hn.ne'])
  have hprod : ∏ φ ∈ (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).erase e, ‖φ a‖ ≤
      (S.card : ℝ) ^ (n.totient - 1) := by
    calc
      _ ≤ ∏ _φ ∈ (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).erase e, (S.card : ℝ) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun φ _ => hbound φ)
      _ = _ := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ e),
          Finset.card_univ, hcard]
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ e), mul_comm _ ‖e a‖, hea] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))

end OMA.X_mo_259177

theorem OMA.solution : type_of% @OMA.S_mo_259177.main :=
  OMA.X_mo_259177.solve
