import OMAStatements.S_mo_462677

/-!
# Proof of MathOverflow 462677

An operator-valued kernel `K(s, t) = φ (star s * t)` is positive definite if and only if it
factors as `φ (star s * t) = (V s).adjoint ∘L V t` into a Hilbert space `K`. In the forward
direction, complex polarization of the quadratic form shows `K` is Hermitian, so
`RKHS.posSemidef_tfae` yields `K.PosSemidef`, and the reproducing kernel Hilbert space
`RKHS.OfKernel K` with its kernel operators `RKHS.kerFun` provides the factorization. Conversely,
the quadratic form equals `⟪∑ t, V t (f t), ∑ s, V s (f s)⟫_ℂ ≥ 0`.
-/

-- Credit: @Oceanswave

open scoped ComplexOrder InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_462677.main := by
  intro G H _ _ _ _ _ φ
  constructor
  · intro hφ
    let B : (G →₀ H) → (G →₀ H) → ℂ := fun f g =>
      g.sum fun s u => f.sum fun t v => ⟪φ (star s * t) v, u⟫_ℂ
    have hB_add_left : ∀ f₁ f₂ g, B (f₁ + f₂) g = B f₁ g + B f₂ g := by
      intro f₁ f₂ g
      dsimp only [B]
      rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun s _ => ?_
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp)]
    have hB_add_right : ∀ f g₁ g₂, B f (g₁ + g₂) = B f g₁ + B f g₂ := by
      intro f g₁ g₂
      dsimp only [B]
      rw [Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp [Finsupp.sum_add])]
    have hB_smul_left : ∀ (c : ℂ) (f g : G →₀ H), B (c • f) g = starRingEnd ℂ c * B f g := by
      intro c f g
      dsimp only [B]
      rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, inner_smul_left]
    have hB_smul_right : ∀ (c : ℂ) (f g : G →₀ H), B f (c • g) = c * B f g := by
      intro c f g
      dsimp only [B]
      rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [inner_smul_right]
    have hB_single : ∀ (a b : G) (x y : H),
        B (Finsupp.single b y) (Finsupp.single a x) = ⟪φ (star a * b) y, x⟫_ℂ := by
      intro a b x y
      dsimp only [B]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    have hB_im : ∀ f : G →₀ H, (B f f).im = 0 := fun f =>
      ((Complex.le_def.mp (hφ f)).2).symm
    have hB_conj : ∀ f g : G →₀ H, starRingEnd ℂ (B g f) = B f g := by
      intro f g
      have h1 : (B (f + g) (f + g)).im = 0 := hB_im (f + g)
      rw [hB_add_left, hB_add_right, hB_add_right] at h1
      have h2 : (B (f + Complex.I • g) (f + Complex.I • g)).im = 0 :=
        hB_im (f + Complex.I • g)
      rw [hB_add_left, hB_add_right, hB_add_right, hB_smul_left, hB_smul_right,
        hB_smul_left, hB_smul_right] at h2
      have hII : starRingEnd ℂ Complex.I * (Complex.I * B g g) = B g g := by
        rw [Complex.conj_I, ← mul_assoc]
        simp
      rw [hII, Complex.conj_I] at h2
      have hf0 := hB_im f
      have hg0 := hB_im g
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.neg_re, Complex.neg_im, hf0, hg0] at h1 h2
      apply Complex.ext
      · simp only [Complex.conj_re]
        linarith
      · simp only [Complex.conj_im]
        linarith
    let K : Matrix G G (H →L[ℂ] H) := Matrix.of fun s t => φ (star s * t)
    have hHerm : K.IsHermitian := by
      refine Matrix.ext fun s t => ContinuousLinearMap.ext fun v => ext_inner_right ℂ fun u => ?_
      have hst := hB_conj (Finsupp.single t v) (Finsupp.single s u)
      rw [hB_single, hB_single] at hst
      simp only [K, Matrix.conjTranspose_apply, Matrix.of_apply,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      rw [← inner_conj_symm, hst]
    have hPSD : K.PosSemidef := by
      have hiff := (RKHS.posSemidef_tfae (K := K)).out 0 2
      refine hiff.mpr ⟨hHerm, fun f => ?_⟩
      rw [Finsupp.sum_comm]
      exact (Complex.le_def.mp (hφ f)).1
    have : Fact K.PosSemidef := ⟨hPSD⟩
    refine ⟨RKHS.OfKernel K, inferInstance, inferInstance, inferInstance,
      RKHS.kerFun (RKHS.OfKernel K), fun s t => ?_⟩
    calc φ (star s * t) = K s t := rfl
      _ = RKHS.kernel (RKHS.OfKernel K) s t := by rw [RKHS.OfKernel.kernel_ofKernel]
      _ = (RKHS.kerFun (RKHS.OfKernel K) s).adjoint ∘L RKHS.kerFun (RKHS.OfKernel K) t :=
          RKHS.kernel_apply (RKHS.OfKernel K) s t
  · rintro ⟨K, _, _, _, V, hV⟩ f
    have hsum : (f.sum fun s u => f.sum fun t v => ⟪φ (star s * t) v, u⟫_ℂ) =
        ⟪f.sum (fun t v => V t v), f.sum (fun s u => V s u)⟫_ℂ := by
      simp_rw [hV, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
      rw [Finsupp.inner_sum]
      simp_rw [Finsupp.sum_inner]
    rw [hsum, Complex.le_def]
    refine ⟨?_, ?_⟩
    · simpa using inner_self_nonneg (𝕜 := ℂ) (x := f.sum fun t v => V t v)
    · simpa using (inner_self_im (𝕜 := ℂ) (x := f.sum fun t v => V t v)).symm
