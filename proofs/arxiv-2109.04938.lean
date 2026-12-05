import OMAStatements.S_arxiv_2109_04938
import Mathlib

open OMA.S_arxiv_2109_04938

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_04938.main := by
  intro n K G V _ _ _ _ _ _ _ _ ρ e χ hχ
  have hζ := IsCyclotomicExtension.zeta_spec n.succ ℚ K
  obtain ⟨σ, hσ⟩ : ∃ σ : K ≃ₐ[ℚ] K, σ = residueAut n K (-1) := ⟨_, rfl⟩
  have hσζ : σ (IsCyclotomicExtension.zeta n.succ ℚ K)
      = (IsCyclotomicExtension.zeta n.succ ℚ K) ^ n := by
    have h1 := hζ.autToPow_spec ℚ σ
    have h2 : hζ.autToPow ℚ σ = -1 := by
      rw [hσ]
      exact (IsCyclotomicExtension.autEquivPow K
        (Polynomial.cyclotomic.irreducible_rat (Nat.succ_pos n))).apply_symm_apply (-1)
    rw [h2] at h1
    rw [← h1]
    congr 1
    simp [ZMod.val_neg_one]
  have hconj : ∀ x : K, e (σ x) = (starRingEnd ℂ) (e x) := by
    have hz : (e (IsCyclotomicExtension.zeta n.succ ℚ K)) ^ (n + 1) = 1 := by
      rw [← map_pow, hζ.pow_eq_one, map_one]
    have hnorm : ‖e (IsCyclotomicExtension.zeta n.succ ℚ K)‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one hz (Nat.succ_ne_zero n)
    have h1 : (e (IsCyclotomicExtension.zeta n.succ ℚ K)) ^ n
        = (e (IsCyclotomicExtension.zeta n.succ ℚ K))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hz)
    have h2 : (starRingEnd ℂ) (e (IsCyclotomicExtension.zeta n.succ ℚ K))
        = (e (IsCyclotomicExtension.zeta n.succ ℚ K))⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      simp
    have hf : e.comp σ.toAlgHom = ((starRingEnd ℂ).comp e.toRingHom).toRatAlgHom := by
      apply (hζ.powerBasis ℚ).algHom_ext
      rw [IsPrimitiveRoot.powerBasis_gen]
      show e (σ (IsCyclotomicExtension.zeta n.succ ℚ K))
        = (starRingEnd ℂ) (e (IsCyclotomicExtension.zeta n.succ ℚ K))
      rw [hσζ, map_pow, h1, h2]
    intro x
    exact DFunLike.congr_fun hf x
  have hinj : Function.Injective e := e.toRingHom.injective
  have hmem : ∀ u : (ZMod n.succ)ˣ, u ∈ definingResidues n χ
      ↔ ∀ g, residueAut n K u (χ g) = χ g := fun u => Iff.rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro him
    rw [hmem, ← hσ]
    intro g
    apply hinj
    rw [hconj, hχ, Complex.conj_eq_iff_im]
    exact him g
  · intro hmem1 g
    rw [hmem, ← hσ] at hmem1
    rw [← Complex.conj_eq_iff_im, ← hχ, ← hconj, hmem1 g]
  · intro hmem1 u hu
    rw [hmem] at hmem1 hu ⊢
    intro g
    rw [neg_eq_neg_one_mul, map_mul, AlgEquiv.mul_apply, hu g, hmem1 g]
  · intro h
    have h1 : (1 : (ZMod n.succ)ˣ) ∈ definingResidues n χ := by
      rw [hmem]
      intro g
      rw [map_one, AlgEquiv.one_apply]
    have h2 := h 1 h1
    exact h2
