import OMAStatements.S_arxiv_2109_04938

open OMA.S_arxiv_2109_04938

private lemma conjugation_on_field (n : ℕ) {K : Type*} [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {n.succ} ℚ K] (e : K →ₐ[ℚ] ℂ) :
    ((Complex.conjAe.restrictScalars ℚ).toAlgHom).comp e =
      e.comp (residueAut n K (-1)).toAlgHom := by
  let ζ : K := IsCyclotomicExtension.zeta n.succ ℚ K
  have hζ : IsPrimitiveRoot ζ n.succ := IsCyclotomicExtension.zeta_spec n.succ ℚ K
  apply (hζ.powerBasis ℚ).algHom_ext
  rw [hζ.powerBasis_gen ℚ]
  change (starRingEnd ℂ) (e ζ) = e (residueAut n K (-1) ζ)
  have hpower := hζ.autToPow_spec ℚ (residueAut n K (-1))
  change ζ ^ ((residueAut n K).symm (residueAut n K (-1)) : ZMod n.succ).val = _ at hpower
  rw [MulEquiv.symm_apply_apply, Units.coe_neg_one, ZMod.val_neg_one] at hpower
  rw [← hpower, map_pow]
  have hroot : (e ζ) ^ n.succ = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  have hinv : (e ζ)⁻¹ = (e ζ) ^ n := by
    have hz : e ζ ≠ 0 := (map_ne_zero e).2 (hζ.ne_zero (Nat.succ_ne_zero n))
    calc
      (e ζ)⁻¹ = (e ζ) ^ n.succ * (e ζ)⁻¹ := by rw [hroot, one_mul]
      _ = (e ζ) ^ n := by rw [pow_succ, mul_assoc, mul_inv_cancel₀ hz, mul_one]
  exact (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hroot (Nat.succ_ne_zero n))).symm.trans hinv

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_04938.main := by
  intro n K G V _ _ _ _ _ _ _ _ ρ e χ hχ
  have hconj (g : G) : (starRingEnd ℂ) (e (χ g)) = e (residueAut n K (-1) (χ g)) :=
    DFunLike.congr_fun (conjugation_on_field n e) (χ g)
  constructor
  · change (∀ g, (ρ.character g).im = 0) ↔ (∀ g, residueAut n K (-1) (χ g) = χ g)
    constructor
    · intro h g
      apply e.injective
      change e (residueAut n K (-1) (χ g)) = e (χ g)
      rw [← hconj g, hχ g, Complex.conj_eq_iff_im]
      exact h g
    · intro h g
      rw [← hχ g, ← Complex.conj_eq_iff_im, hconj g, h g]
  · change (∀ g, residueAut n K (-1) (χ g) = χ g) ↔
      ∀ u, (∀ g, residueAut n K u (χ g) = χ g) →
        ∀ g, residueAut n K (-u) (χ g) = χ g
    constructor
    · intro h u hu g
      rw [neg_eq_neg_one_mul, map_mul]
      change residueAut n K (-1) (residueAut n K u (χ g)) = χ g
      rw [hu, h]
    · intro h
      exact h 1 (by simp)
