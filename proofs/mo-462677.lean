import OMAStatements.S_mo_462677

namespace OMA.X_mo_462677

open OMA.S_mo_462677
open scoped ComplexOrder InnerProductSpace

section
variable {G H : Type} [Group G] [StarMul G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable def B (φ : G → H →L[ℂ] H) (f g : G →₀ H) : ℂ :=
  f.sum fun s u => g.sum fun t v => ⟪φ (star s * t) v, u⟫_ℂ

theorem B_add_left (φ : G → H →L[ℂ] H) (f₁ f₂ g : G →₀ H) :
    B φ (f₁ + f₂) g = B φ f₁ g + B φ f₂ g := by
  unfold B
  rw [Finsupp.sum_add_index']
  · intro s; simp
  · intro s u₁ u₂
    rw [← Finsupp.sum_add]
    apply Finsupp.sum_congr; intro t _; rw [inner_add_right]

theorem B_smul_left (φ : G → H →L[ℂ] H) (c : ℂ) (f g : G →₀ H) :
    B φ (c • f) g = c * B φ f g := by
  unfold B
  rw [Finsupp.sum_smul_index' (fun s => by simp)]
  simp only [Finsupp.sum, Finset.mul_sum, inner_smul_right]

theorem B_add_right (φ : G → H →L[ℂ] H) (f g₁ g₂ : G →₀ H) :
    B φ f (g₁ + g₂) = B φ f g₁ + B φ f g₂ := by
  unfold B
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr; intro s _
  rw [Finsupp.sum_add_index']
  · intro t; simp
  · intro t v₁ v₂; rw [map_add, inner_add_left]

theorem B_smul_right (φ : G → H →L[ℂ] H) (c : ℂ) (f g : G →₀ H) :
    B φ f (c • g) = (starRingEnd ℂ) c * B φ f g := by
  unfold B
  have key : ∀ (s : G) (u : H), ((c • g).sum fun t v => ⟪φ (star s * t) v, u⟫_ℂ) =
      (starRingEnd ℂ) c * (g.sum fun t v => ⟪φ (star s * t) v, u⟫_ℂ) := by
    intro s u
    rw [Finsupp.sum_smul_index' (fun t => by simp)]
    simp only [Finsupp.sum, Finset.mul_sum, map_smul, inner_smul_left]
  simp only [key]
  simp only [Finsupp.sum, Finset.mul_sum]

theorem B_single (φ : G → H →L[ℂ] H) (s t : G) (u v : H) :
    B φ (Finsupp.single s u) (Finsupp.single t v) = ⟪φ (star s * t) v, u⟫_ℂ := by
  unfold B
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp
  · simp

theorem B_herm (φ : G → H →L[ℂ] H) (hpd : PositiveDefinite φ) (f g : G →₀ H) :
    B φ g f = (starRingEnd ℂ) (B φ f g) := by
  have hr : ∀ h, (B φ h h).im = 0 := fun h => by
    have := hpd h
    exact (Complex.nonneg_iff.mp this).2.symm
  have h1 := hr (f + g)
  have h2 := hr (f + Complex.I • g)
  have hf := hr f
  have hg := hr g
  simp only [B_add_left, B_add_right, B_smul_left, B_smul_right, Complex.add_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im] at h1 h2
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im] at h2
  apply Complex.ext
  · rw [Complex.conj_re]; linarith
  · rw [Complex.conj_im]; linarith

end

theorem X_main : ∀ (G H : Type) [Group G] [StarMul G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (φ : G → H →L[ℂ] H),
    PositiveDefinite φ ↔
      ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (V : G → H →L[ℂ] K),
        ∀ s t, φ (star s * t) = (V s).adjoint ∘L V t := by
  intro G H _ _ _ _ _ φ
  constructor
  · intro hpd
    set Km : Matrix G G (H →L[ℂ] H) := Matrix.of fun s t => φ (star s * t) with hKm
    have herm : Km.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      simp only [hKm, Matrix.of_apply, ContinuousLinearMap.star_eq_adjoint]
      ext v
      refine ext_inner_right ℂ fun u => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      have h := B_herm φ hpd (Finsupp.single j v) (Finsupp.single i u)
      rw [B_single, B_single] at h
      rw [h, inner_conj_symm]
    have h3 : Km.IsHermitian ∧ ∀ (vv : G →₀ H),
        0 ≤ RCLike.re (vv.sum fun x w => vv.sum fun x' w' => ⟪Km x' x w, w'⟫_ℂ) := by
      refine ⟨herm, fun vv => ?_⟩
      rw [Finsupp.sum_comm]
      simp only [hKm, Matrix.of_apply]
      exact (Complex.nonneg_iff.mp (hpd vv)).1
    have hpsd : Km.PosSemidef := ((RKHS.posSemidef_tfae (K := Km)).out 2 0).mp h3
    have : Fact Km.PosSemidef := ⟨hpsd⟩
    refine ⟨RKHS.OfKernel Km, inferInstance, inferInstance, inferInstance,
      fun s => RKHS.kerFun (RKHS.OfKernel Km) s, fun s t => ?_⟩
    have h := congrFun (congrFun (RKHS.OfKernel.kernel_ofKernel (K := Km)) s) t
    rw [RKHS.kernel_apply] at h
    rw [h, hKm, Matrix.of_apply]
  · rintro ⟨K, _, _, _, V, hV⟩ f
    simp only [hV, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    have e : (f.sum fun s u => f.sum fun t v => ⟪V t v, V s u⟫_ℂ) =
        ⟪f.sum fun t v => V t v, f.sum fun s u => V s u⟫_ℂ := by
      rw [Finsupp.inner_sum]
      apply Finsupp.sum_congr; intro s _
      rw [Finsupp.sum_inner]
    rw [e, inner_self_eq_norm_sq_to_K]
    have h0 : (0 : ℂ) ≤ ((‖f.sum fun t v => V t v‖ ^ 2 : ℝ) : ℂ) :=
      Complex.zero_le_real.mpr (by positivity)
    rw [Complex.ofReal_pow] at h0
    exact h0

end OMA.X_mo_462677

theorem OMA.solution : type_of% @OMA.S_mo_462677.main := OMA.X_mo_462677.X_main
