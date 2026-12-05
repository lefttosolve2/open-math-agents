import OMAStatements.S_mo_462677

open scoped ComplexOrder InnerProductSpace
open ContinuousLinearMap OMA.S_mo_462677

private theorem kernelHermitian {G H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Matrix G G (H →L[ℂ] H))
    (h : ∀ f : G →₀ H, 0 ≤ f.sum fun s u => f.sum fun t v => ⟪K s t v, u⟫_ℂ) :
    K.IsHermitian := by
  classical
  have hdiag (s : G) (u : H) : 0 ≤ ⟪K s s u, u⟫_ℂ := by
    simpa [Finsupp.sum_single_index] using h (Finsupp.single s u)
  have hpair (s t : G) (hst : s ≠ t) (u v : H) :
      0 ≤ (⟪K s s u, u⟫_ℂ + ⟪K s t v, u⟫_ℂ) +
        (⟪K t s u, v⟫_ℂ + ⟪K t t v, v⟫_ℂ) := by
    have hz (i : G) : ((Finsupp.single s u + Finsupp.single t v).sum
        fun j w => ⟪K i j w, (0 : H)⟫_ℂ) = 0 := by simp
    let f := Finsupp.single s u + Finsupp.single t v
    have hf := h f
    rw [show f = Finsupp.single s u + Finsupp.single t v from rfl,
      Finsupp.sum_single_add_single s t u v
        (fun i a => (Finsupp.single s u + Finsupp.single t v).sum fun j b => ⟪K i j b, a⟫_ℂ)
        hst hz] at hf
    simpa only [Finsupp.sum_single_add_single s t u v
      (fun j b => ⟪K s j b, u⟫_ℂ) hst (fun j => by rw [map_zero, inner_zero_left]),
      Finsupp.sum_single_add_single s t u v
      (fun j b => ⟪K t j b, v⟫_ℂ) hst (fun j => by rw [map_zero, inner_zero_left])] using hf
  apply Matrix.ext
  intro s t
  change (K t s).adjoint = K s t
  by_cases hst : s = t
  · subst t
    have hpos := (ContinuousLinearMap.isPositive_iff_complex (K s s)).2 fun u => by
      have hu := Complex.nonneg_iff.mp (hdiag s u)
      exact ⟨Complex.ext (by simp) (by simpa using hu.2), hu.1⟩
    exact (isSelfAdjoint_iff_isSymmetric.mpr hpos.isSymmetric).star_eq
  · ext u
    apply ext_inner_right ℂ
    intro v
    rw [adjoint_inner_left, ← inner_conj_symm u (K t s v)]
    have h0 := (Complex.nonneg_iff.mp (hpair s t hst v u)).2
    have hI := (Complex.nonneg_iff.mp (hpair s t hst v (Complex.I • u))).2
    have hs := (Complex.nonneg_iff.mp (hdiag s v)).2
    have ht := (Complex.nonneg_iff.mp (hdiag t u)).2
    have htI := (Complex.nonneg_iff.mp (hdiag t (Complex.I • u))).2
    simp only [Complex.add_im] at h0 hI
    rw [← hs, ← htI] at hI
    simp only [map_smul, inner_smul_left, inner_smul_right, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
      zero_mul, one_mul, neg_one_mul, zero_add] at hI
    apply Complex.ext
    · simp only [Complex.conj_re]
      linarith
    · simp only [Complex.conj_im]
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_462677.main := by
  intro G H _ _ _ _ _ φ
  classical
  let K : Matrix G G (H →L[ℂ] H) := fun s t => φ (star s * t)
  constructor
  · intro h
    have htest : K.IsHermitian ∧ ∀ (f : G →₀ H),
        0 ≤ Complex.re (f.sum fun t v => f.sum fun s u => ⟪K s t v, u⟫_ℂ) := by
      refine ⟨kernelHermitian K h, fun f => ?_⟩
      rw [Finsupp.sum_comm]
      exact (Complex.nonneg_iff.mp (h f)).1
    have hK : K.PosSemidef := ((RKHS.posSemidef_tfae (K := K)).out 2 0).mp htest
    have : Fact K.PosSemidef := ⟨hK⟩
    refine ⟨RKHS.OfKernel K, inferInstance, inferInstance, inferInstance,
      RKHS.kerFun (RKHS.OfKernel K), fun s t => ?_⟩
    rw [← RKHS.kernel_apply, RKHS.OfKernel.kernel_ofKernel]
  · rintro ⟨L, _, _, _, V, hV⟩ f
    simp_rw [hV, comp_apply, adjoint_inner_left, ← Finsupp.sum_inner, ← Finsupp.inner_sum]
    rw [inner_self_eq_norm_sq_to_K]
    exact pow_nonneg (Complex.zero_le_real.mpr (norm_nonneg (f.sum fun i v => V i v))) 2
