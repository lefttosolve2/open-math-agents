import OMAStatements.S_mo_259177
open OMA.S_mo_259177
namespace OMAAux_S_mo_259177

theorem main_aux :
    ∀ (n : ℕ) (z : ℂ), 0 < n → IsPrimitiveRoot z n →
      ∀ S : Finset (Fin n), (∑ i ∈ S, z ^ i.val) ≠ 0 →
        1 ≤ ‖∑ i ∈ S, z ^ i.val‖ * (S.card : ℝ) ^ (n.totient - 1)  := by
  classical
  intro n z hn hz S hne
  have hint : IsIntegral ℚ z := (hz.isIntegral hn).tower_top
  let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hint
  let ζ : K := IntermediateField.AdjoinSimple.gen ℚ z
  have hζ : (ζ : ℂ) = z := IntermediateField.AdjoinSimple.coe_gen ℚ z
  have hζn : ζ ^ n = 1 := by
    apply Subtype.ext
    simpa [hζ] using hz.pow_eq_one
  have hrank : Module.finrank ℚ K = n.totient := by
    rw [IntermediateField.adjoin.finrank hint, ← Polynomial.cyclotomic_eq_minpoly_rat hz hn,
      Polynomial.natDegree_cyclotomic]
  set β : K := ∑ i ∈ S, ζ ^ i.val with hβ
  have valβ : K.val β = ∑ i ∈ S, z ^ i.val := by
    rw [hβ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow]
    exact congrArg (fun w : ℂ => w ^ i.val) hζ
  have β0 : β ≠ 0 := by
    intro h
    rw [h, map_zero] at valβ
    exact hne valβ.symm
  have βint : IsIntegral ℤ β := by
    refine IsIntegral.sum _ fun i _ => IsIntegral.pow ?_ _
    exact IsIntegral.of_pow hn (by rw [hζn]; exact isIntegral_one)
  have normint : IsIntegral ℤ (Algebra.norm ℚ β) := Algebra.isIntegral_norm ℚ βint
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp normint
  have m0 : m ≠ 0 := by
    intro h
    rw [h, map_zero] at hm
    exact (Algebra.norm_ne_zero_iff.mpr β0) hm.symm
  have hprod := Algebra.norm_eq_prod_embeddings ℚ ℂ β
  have one_le : (1 : ℝ) ≤ ∏ σ : K →ₐ[ℚ] ℂ, ‖σ β‖ := by
    rw [← norm_prod, ← hprod, ← hm]
    have : (algebraMap ℚ ℂ) (algebraMap ℤ ℚ m) = (m : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs m0
  have le : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ β‖ ≤ (S.card : ℝ) := by
    intro σ
    rw [hβ, map_sum]
    refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
    have : ∀ i ∈ S, ‖σ (ζ ^ i.val)‖ = 1 := by
      intro i _
      have h1 : ‖σ ζ‖ = 1 :=
        Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζn, map_one]) hn.ne'
      rw [map_pow, norm_pow, h1, one_pow]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
  have card : Fintype.card (K →ₐ[ℚ] ℂ) = n.totient := by
    rw [AlgHom.card, hrank]
  rw [← Finset.mul_prod_erase Finset.univ (fun σ : K →ₐ[ℚ] ℂ => ‖σ β‖) (Finset.mem_univ K.val)] at one_le
  have e1 : ‖K.val β‖ = ‖∑ i ∈ S, z ^ i.val‖ := congrArg norm valβ
  refine le_trans (le_of_le_of_eq one_le (congrArg (fun r : ℝ => r * ∏ σ ∈ Finset.univ.erase K.val, ‖σ β‖) e1)) (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine le_trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun σ _ => le σ)) (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  congr 2
end OMAAux_S_mo_259177

theorem OMA.solution : type_of% @OMA.S_mo_259177.main := by exact @OMAAux_S_mo_259177.main_aux
