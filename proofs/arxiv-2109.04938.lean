import OMAStatements.S_arxiv_2109_04938

namespace OMA.S_arxiv_2109_04938

private lemma residueAut_neg_one_conj (n : ℕ) (K : Type*) [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {n.succ} ℚ K] (e : K →ₐ[ℚ] ℂ) (x : K) :
    e (residueAut n K (-1) x) = starRingEnd ℂ (e x) := by
  let ζ : K := IsCyclotomicExtension.zeta n.succ ℚ K
  have hζ : IsPrimitiveRoot ζ n.succ := IsCyclotomicExtension.zeta_spec n.succ ℚ K
  have hirr := Polynomial.cyclotomic.irreducible_rat (Nat.succ_pos n)
  have hpow : residueAut n K (-1) ζ = ζ ^ ((-1 : (ZMod n.succ)ˣ) : ZMod n.succ).val := by
    have hspec := hζ.autToPow_spec ℚ (residueAut n K (-1))
    have hval : hζ.autToPow ℚ (residueAut n K (-1)) = -1 :=
      (IsCyclotomicExtension.autEquivPow K hirr).apply_symm_apply (-1)
    rw [hval] at hspec
    exact hspec.symm
  have hmul_one : residueAut n K (-1) ζ * ζ = 1 := by
    rw [hpow, ← pow_succ]
    have hdvd : n.succ ∣ ((-1 : (ZMod n.succ)ˣ) : ZMod n.succ).val + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      simp
    rcases hdvd with ⟨k, hk⟩
    rw [hk, pow_mul, hζ.pow_eq_one, one_pow]
  have heζ_pow : (e ζ) ^ n.succ = 1 := by
    rw [← map_pow, hζ.pow_eq_one, map_one]
  have heζ_norm : ‖e ζ‖ = 1 := by
    have h1 : ‖e ζ‖ ^ n.succ = 1 := by
      rw [← norm_pow, heζ_pow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero n)).mp h1
  have heζ_mul_conj : starRingEnd ℂ (e ζ) * e ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, heζ_norm]
    simp
  have heζ_ne : e ζ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at heζ_mul_conj
    exact zero_ne_one heζ_mul_conj
  have hagree_ζ : e (residueAut n K (-1) ζ) = starRingEnd ℂ (e ζ) := by
    apply mul_right_cancel₀ heζ_ne
    rw [← map_mul, hmul_one, map_one, heζ_mul_conj]
  let φ₁ : K →ₐ[ℚ] ℂ := e.comp (residueAut n K (-1)).toAlgHom
  let φ₂ : K →ₐ[ℚ] ℂ := (Complex.conjAe.toAlgHom.restrictScalars ℚ).comp e
  have hφ : φ₁ = φ₂ := by
    refine (hζ.powerBasis ℚ).algHom_ext ?_
    simpa [φ₁, φ₂, IsPrimitiveRoot.powerBasis_gen] using hagree_ζ
  exact congrArg (fun f : K →ₐ[ℚ] ℂ => f x) hφ

private lemma w_main : ∀ (n : ℕ) (K G V : Type*) [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {n.succ} ℚ K] [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (e : K →ₐ[ℚ] ℂ)
    (χ : G → K), (∀ g, e (χ g) = ρ.character g) →
    ((∀ g, (ρ.character g).im = 0) ↔ -1 ∈ definingResidues n χ) ∧
      (-1 ∈ definingResidues n χ ↔ ∀ u ∈ definingResidues n χ, -u ∈ definingResidues n χ) := by
  intro n K G V _ _ _ _ _ _ _ _ ρ e χ hχ
  constructor
  · constructor
    · intro him g
      have hconj : starRingEnd ℂ (e (χ g)) = e (χ g) := by
        rw [hχ g, Complex.conj_eq_iff_im]
        exact him g
      rw [← residueAut_neg_one_conj n K e (χ g)] at hconj
      exact e.injective hconj
    · intro hm1 g
      rw [← Complex.conj_eq_iff_im, ← hχ g, ← residueAut_neg_one_conj n K e (χ g), hm1 g]
  · constructor
    · intro hm1 u hu g
      rw [show -u = (-1 : (ZMod n.succ)ˣ) * u by simp, map_mul]
      change residueAut n K (-1) (residueAut n K u (χ g)) = χ g
      rw [hu g, hm1 g]
    · intro hneg
      have h1 : (1 : (ZMod n.succ)ˣ) ∈ definingResidues n χ := fun g => by
        simp [map_one]
      exact hneg 1 h1

end OMA.S_arxiv_2109_04938

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_04938.main := OMA.S_arxiv_2109_04938.w_main
