import OMAStatements.S_mo_259177
import Mathlib

/-!
Work in the cyclotomic field K = Q(zeta_n). The sum beta of the powers of zeta is an algebraic
integer, nonzero since one embedding sends it to the given complex sum. Its norm is a nonzero
integer, equal to the product of its images under the n.totient embeddings into C. Each image has
absolute value at most S.card, which gives the bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_259177.main := by
  classical
  intro n z hpos hz S hS
  have hn0 : NeZero n := ⟨by omega⟩
  have hnQ : NeZero (n : ℚ) := ⟨by exact_mod_cast hn0.out⟩
  have hcyc : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  obtain ⟨ζ, hζ⟩ : ∃ ζ : CyclotomicField n ℚ, IsPrimitiveRoot ζ n :=
    ⟨_, IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)⟩
  have hirr : Irreducible (Polynomial.cyclotomic n ℚ) := Polynomial.cyclotomic.irreducible_rat hpos
  have he : ∀ φ : CyclotomicField n ℚ →ₐ[ℚ] ℂ,
      ((hζ.embeddingsEquivPrimitiveRoots ℂ hirr φ : primitiveRoots n ℂ) : ℂ) = φ ζ := fun _ => rfl
  have hcard : Fintype.card (CyclotomicField n ℚ →ₐ[ℚ] ℂ) = n.totient := by
    rw [Fintype.card_congr (hζ.embeddingsEquivPrimitiveRoots ℂ hirr), Fintype.card_coe,
      Complex.card_primitiveRoots]
  obtain ⟨β, hβdef⟩ : ∃ β : CyclotomicField n ℚ, β = ∑ i ∈ S, ζ ^ i.val := ⟨_, rfl⟩
  have hmem : z ∈ primitiveRoots n ℂ := (mem_primitiveRoots hpos).mpr hz
  obtain ⟨φ0, hφ0⟩ : ∃ φ0 : CyclotomicField n ℚ →ₐ[ℚ] ℂ,
      φ0 = (hζ.embeddingsEquivPrimitiveRoots ℂ hirr).symm ⟨z, hmem⟩ := ⟨_, rfl⟩
  have hφ0z : φ0 ζ = z := by
    rw [← he, hφ0, Equiv.apply_symm_apply]
  have hφβ : ∀ φ : CyclotomicField n ℚ →ₐ[ℚ] ℂ, φ β = ∑ i ∈ S, (φ ζ) ^ i.val := fun φ => by
    rw [hβdef, map_sum]
    simp only [map_pow]
  have hbound : ∀ φ : CyclotomicField n ℚ →ₐ[ℚ] ℂ, ‖φ β‖ ≤ (S.card : ℝ) := by
    intro φ
    have h1 : ‖φ ζ‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ.pow_eq_one, map_one]) (by omega)
    rw [hφβ]
    calc ‖∑ i ∈ S, (φ ζ) ^ i.val‖ ≤ ∑ i ∈ S, ‖(φ ζ) ^ i.val‖ := norm_sum_le _ _
      _ = S.card := by simp [norm_pow, h1]
  have hα : φ0 β = ∑ i ∈ S, z ^ i.val := by rw [hφβ, hφ0z]
  have hβ : β ≠ 0 := by
    intro h
    apply hS
    rw [← hα, h, map_zero]
  have hint : IsIntegral ℤ β := by
    rw [hβdef]
    exact IsIntegral.sum _ (fun i _ => (hζ.isIntegral hpos).pow _)
  have hNint : IsIntegral ℤ (Algebra.norm ℚ β) := Algebra.isIntegral_norm ℚ hint
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hNint
  have hN0 : Algebra.norm ℚ β ≠ 0 := Algebra.norm_ne_zero_iff.mpr hβ
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hN0
    rw [← hm, map_zero]
  have hprod := Algebra.norm_eq_prod_embeddings ℚ ℂ β
  rw [← Finset.mul_prod_erase Finset.univ (fun σ : CyclotomicField n ℚ →ₐ[ℚ] ℂ => σ β)
    (Finset.mem_univ φ0)] at hprod
  have h1 : (1 : ℝ) ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ β)‖ := by
    rw [← hm]
    have : algebraMap ℚ ℂ (algebraMap ℤ ℚ m) = (m : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hm0
  rw [hprod, norm_mul, Complex.norm_prod, hα] at h1
  have hF : ∏ σ ∈ Finset.univ.erase φ0, ‖σ β‖ ≤ (S.card : ℝ) ^ (n.totient - 1) := by
    calc ∏ σ ∈ Finset.univ.erase φ0, ‖σ β‖ ≤ ∏ _σ ∈ Finset.univ.erase φ0, (S.card : ℝ) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun σ _ => hbound σ)
      _ = (S.card : ℝ) ^ (n.totient - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            hcard]
  calc (1 : ℝ) ≤ _ := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left hF (norm_nonneg _)
