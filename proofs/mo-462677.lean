import OMAStatements.S_mo_462677
import Mathlib

open scoped ComplexOrder InnerProductSpace

namespace OMA.Aux462677

variable {G H : Type} [Group G] [StarMul G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (φ : G → H →L[ℂ] H)

theorem single_nonneg (hpd : OMA.S_mo_462677.PositiveDefinite φ) (s : G) (u : H) :
    0 ≤ ⟪φ (star s * s) u, u⟫_ℂ := by
  have h := hpd (Finsupp.single s u)
  simpa [Finsupp.sum_single_index] using h

theorem pair_nonneg (hpd : OMA.S_mo_462677.PositiveDefinite φ) (s t : G) (u v : H) :
    0 ≤ ⟪φ (star s * s) u, u⟫_ℂ + ⟪φ (star s * t) v, u⟫_ℂ +
      (⟪φ (star t * s) u, v⟫_ℂ + ⟪φ (star t * t) v, v⟫_ℂ) := by
  have h := hpd (Finsupp.single s u + Finsupp.single t v)
  have e : ∀ (a : G) (b : H), ((Finsupp.single s u + Finsupp.single t v).sum
      fun t' v' => ⟪φ (star a * t') v', b⟫_ℂ) =
      ⟪φ (star a * s) u, b⟫_ℂ + ⟪φ (star a * t) v, b⟫_ℂ := by
    intro a b
    rw [Finsupp.sum_add_index' (by simp) (by intro x y z; simp)]
    simp [Finsupp.sum_single_index]
  simp only [e] at h
  rw [Finsupp.sum_add_index' (by simp) (by intro x y z; simp; ring)] at h
  simpa [Finsupp.sum_single_index] using h

theorem herm (hpd : OMA.S_mo_462677.PositiveDefinite φ) (s t : G) (u v : H) :
    ⟪v, φ (star t * s) u⟫_ℂ = ⟪φ (star s * t) v, u⟫_ℂ := by
  have hA := (Complex.nonneg_iff.mp (single_nonneg φ hpd s u)).2
  have hC := (Complex.nonneg_iff.mp (single_nonneg φ hpd t v)).2
  have h1 := (Complex.nonneg_iff.mp (pair_nonneg φ hpd s t u v)).2
  have h2 := (Complex.nonneg_iff.mp (pair_nonneg φ hpd s t u (Complex.I • v))).2
  simp only [map_smul, inner_smul_left, inner_smul_right, Complex.add_im, Complex.mul_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im] at h1 h2
  rw [← inner_conj_symm]
  apply Complex.ext
  · simp only [Complex.conj_re]; linarith
  · simp only [Complex.conj_im]; linarith

end OMA.Aux462677

theorem OMA.solution : type_of% @OMA.S_mo_462677.main := by
  intro G H _ _ _ _ _ φ
  constructor
  · intro hpd
    let K : Matrix G G (H →L[ℂ] H) := Matrix.of fun s t => φ (star s * t)
    have hherm : K.IsHermitian := by
      refine Matrix.IsHermitian.ext fun s t => ?_
      rw [ContinuousLinearMap.star_eq_adjoint]
      refine ContinuousLinearMap.ext fun v => ext_inner_right ℂ fun u => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact OMA.Aux462677.herm φ hpd s t u v
    have hpsd : K.PosSemidef := by
      have hiff : K.PosSemidef ↔ K.IsHermitian ∧ ∀ vv : G →₀ H,
          0 ≤ RCLike.re (vv.sum fun x w => vv.sum fun x' w' => ⟪K x' x w, w'⟫_ℂ) :=
        RKHS.posSemidef_tfae.out 0 2
      refine hiff.mpr ⟨hherm, fun vv => ?_⟩
      have h := hpd vv
      rw [Finsupp.sum_comm] at h
      exact (RCLike.nonneg_iff.mp h).1
    have hfact : Fact K.PosSemidef := ⟨hpsd⟩
    refine ⟨RKHS.OfKernel K, inferInstance, inferInstance, inferInstance,
      fun s => RKHS.kerFun (RKHS.OfKernel K) s, fun s t => ?_⟩
    have h := RKHS.kernel_apply (RKHS.OfKernel K) s t
    rw [RKHS.OfKernel.kernel_ofKernel] at h
    exact h
  · rintro ⟨K, i1, i2, i3, V, hV⟩ f
    have e : (f.sum fun s u => f.sum fun t v => ⟪φ (star s * t) v, u⟫_ℂ) =
        ⟪f.sum fun t v => V t v, f.sum fun s u => V s u⟫_ℂ := by
      simp only [hV, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
        Finsupp.sum_inner, Finsupp.inner_sum]
    rw [e]
    exact RCLike.nonneg_iff.mpr ⟨inner_self_nonneg, inner_self_im _⟩
