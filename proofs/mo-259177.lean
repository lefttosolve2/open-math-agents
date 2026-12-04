import OMAStatements.S_mo_259177
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Analysis.Complex.Norm

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_259177.main := by
  classical
  intro n z hn hz S hsum
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  have hzIntegral : IsIntegral ℤ z :=
    IsIntegral.of_pow hn (hz.pow_eq_one ▸ isIntegral_one)
  let : IsCyclotomicExtension {n} ℚ K := by
    change IsCyclotomicExtension {n} ℚ (IntermediateField.adjoin ℚ {z}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (hzIntegral.tower_top (A := ℚ)).isAlgebraic]
    exact hz.adjoin_isCyclotomicExtension ℚ
  let : FiniteDimensional ℚ K := IsCyclotomicExtension.finite_of_singleton n ℚ K
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  let inclusion : K →ₐ[ℚ] ℂ := K.val
  let root : K := ⟨z, IntermediateField.subset_adjoin ℚ {z} (Set.mem_singleton z)⟩
  have hroot : root ^ n = 1 := Subtype.val_injective hz.pow_eq_one
  let total : K := ∑ i ∈ S, root ^ i.val
  have htotal : inclusion total = ∑ i ∈ S, z ^ i.val := by
    simp only [total, map_sum, map_pow]
    rfl
  have htotalNe : total ≠ 0 := by
    intro h
    apply hsum
    rw [← htotal, h, map_zero]
  have hrootIntegral : IsIntegral ℤ root :=
    IsIntegral.of_pow hn (hroot ▸ isIntegral_one)
  have htotalIntegral : IsIntegral ℤ total :=
    IsIntegral.sum _ fun i _ => hrootIntegral.pow i.val
  have hnormNe : Algebra.norm ℚ total ≠ 0 := Algebra.norm_ne_zero_iff.mpr htotalNe
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (Algebra.isIntegral_norm (K := ℚ) htotalIntegral)
  have haNe : a ≠ 0 := by
    intro h
    exact hnormNe (by simpa [h] using ha.symm)
  have haAbs : (1 : ℤ) ≤ |a| := Int.one_le_abs haNe
  have haNorm : (1 : ℝ) ≤ ‖(a : ℂ)‖ := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast haAbs
  have hprod : (a : ℂ) = ∏ σ : K ≃ₐ[ℚ] K, inclusion (σ total) := by
    have h := congrArg inclusion (Algebra.norm_eq_prod_automorphisms ℚ total)
    simp only [AlgHom.commutes, map_prod] at h
    simpa [← ha] using h
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = n.totient := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank,
      IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat hn)]
  have hbound (σ : K ≃ₐ[ℚ] K) : ‖inclusion (σ total)‖ ≤ (S.card : ℝ) := by
    let f : K →ₐ[ℚ] ℂ := inclusion.comp σ.toAlgHom
    change ‖f total‖ ≤ _
    have hf : f root ^ n = 1 := by rw [← map_pow, hroot, map_one]
    have hfNorm : ‖f root‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hf (NeZero.ne n)
    simp only [total, map_sum, map_pow]
    calc
      ‖∑ i ∈ S, f root ^ i.val‖ ≤ ∑ i ∈ S, ‖f root ^ i.val‖ := norm_sum_le _ _
      _ = (S.card : ℝ) := by simp [norm_pow, hfNorm]
  let identity : K ≃ₐ[ℚ] K := AlgEquiv.refl
  let others := (Finset.univ : Finset (K ≃ₐ[ℚ] K)).erase identity
  have hothers : others.card = n.totient - 1 := by
    simp [others, hcard]
  have hsplit : (∏ σ : K ≃ₐ[ℚ] K, ‖inclusion (σ total)‖) =
      ‖inclusion total‖ * ∏ σ ∈ others, ‖inclusion (σ total)‖ := by
    simpa [others, identity, mul_comm] using
      (Finset.prod_erase_mul Finset.univ (fun σ : K ≃ₐ[ℚ] K => ‖inclusion (σ total)‖)
        (Finset.mem_univ identity)).symm
  calc
    1 ≤ ‖(a : ℂ)‖ := haNorm
    _ = ∏ σ : K ≃ₐ[ℚ] K, ‖inclusion (σ total)‖ := by rw [hprod, Complex.norm_prod]
    _ = ‖inclusion total‖ * ∏ σ ∈ others, ‖inclusion (σ total)‖ := hsplit
    _ ≤ ‖inclusion total‖ * ∏ _σ ∈ others, (S.card : ℝ) := by
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun σ _ => hbound σ)) (norm_nonneg _)
    _ = _ := by rw [Finset.prod_const, hothers, htotal]
