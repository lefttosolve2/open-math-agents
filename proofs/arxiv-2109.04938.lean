import OMAStatements.S_arxiv_2109_04938

open IsCyclotomicExtension OMA.S_arxiv_2109_04938

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_04938.main := by
  intro n K G V _ _ _ _ _ _ _ _ ρ e χ hχ
  let N := n.succ
  let u : (ZMod N)ˣ := -1
  let τ : K ≃ₐ[ℚ] K := residueAut n K u
  let z := zeta N ℚ K
  have hz : IsPrimitiveRoot z N := zeta_spec N ℚ K
  have ht : hz.autToPow ℚ τ = u := by
    exact (IsCyclotomicExtension.autEquivPow K
      (Polynomial.cyclotomic.irreducible_rat (Nat.succ_pos n))).apply_symm_apply u
  have hτ : τ z = z ^ (u : ZMod N).val := by
    have h := hz.autToPow_spec ℚ τ
    rw [ht] at h
    exact h.symm
  have hpow : (e z)^N = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
  have hne : e z ≠ 0 := fun h => by simp [h, show N ≠ 0 from n.succ_ne_zero] at hpow
  have hn : N ∣ (u : ZMod N).val + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    simp [u]
  have hinv : (e z)^((u : ZMod N).val) = (e z)⁻¹ := by
    apply mul_right_cancel₀ hne
    rw [← pow_succ, inv_mul_cancel₀ hne]
    obtain ⟨q,hq⟩ := hn
    rw [hq,pow_mul,hpow,one_pow]
  have hconj : (starRingEnd ℂ) (e z) = (e z)⁻¹ := by
    apply mul_left_cancel₀ hne
    rw [Complex.mul_conj', Complex.norm_eq_one_of_pow_eq_one hpow (by omega : N ≠ 0),
      Complex.ofReal_one, one_pow, mul_inv_cancel₀ hne]
  let ce := (Complex.conjAe.restrictScalars ℚ).toAlgHom
  have hmap : e.comp τ.toAlgHom = ce.comp e := by
    apply (hz.powerBasis ℚ).algHom_ext
    rw [hz.powerBasis_gen ℚ]
    change e (τ z) = (starRingEnd ℂ) (e z)
    rw [hτ,map_pow,hinv,hconj]
  have hh (x : K) : e (τ x) = (starRingEnd ℂ) (e x) := DFunLike.congr_fun hmap x
  constructor
  · constructor
    · intro hr g
      apply e.injective
      change e (τ (χ g)) = e (χ g)
      rw [hh,hχ]
      exact Complex.conj_eq_iff_im.mpr (hr g)
    · intro hu g
      apply Complex.conj_eq_iff_im.mp
      rw [← hχ, ← hh]
      exact congrArg e (hu g)
  · have hone : (1 : (ZMod N)ˣ) ∈ definingResidues n χ := by
      intro g
      change residueAut n K 1 (χ g) = χ g
      rw [map_one]
      rfl
    constructor
    · intro h v hv g
      have hvn : -v = u * v := by apply Units.ext; simp [u]
      rw [hvn, map_mul]
      change (residueAut n K u) ((residueAut n K v) (χ g)) = χ g
      rw [hv g]
      exact h g
    · intro h
      exact h 1 hone
