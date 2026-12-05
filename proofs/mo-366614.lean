import OMAStatements.S_mo_366614
import Mathlib

/-!
Take `f` to be complex conjugation: it is continuous but not complex differentiable
(its derivative at `0` would be `1` along the real axis and `-1` along the imaginary
axis). For every lift problem, `T` is translation by `algebraMap (f z - z)`, which is
natural in the algebra and does not change the dual-number coordinate.
-/

theorem OMA.solution : type_of% @OMA.S_mo_366614.main := by
  have hnd : ¬ Differentiable ℂ (fun z : ℂ => (starRingEnd ℂ) z) := by
    intro h
    obtain ⟨c, hc0⟩ : ∃ c, HasDerivAt (fun z : ℂ => (starRingEnd ℂ) z) c 0 :=
      ⟨_, (h 0).hasDerivAt⟩
    have hc : HasDerivAt (fun z : ℂ => (starRingEnd ℂ) z) c ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      exact hc0
    have e1 : (fun y : ℝ => (starRingEnd ℂ) (y : ℂ)) = fun y : ℝ => ((id y : ℝ) : ℂ) := by
      funext y
      exact Complex.conj_ofReal y
    have h1 : HasDerivAt (fun y : ℝ => (starRingEnd ℂ) (y : ℂ)) 1 0 := by
      rw [e1]
      have := (hasDerivAt_id (0 : ℝ)).ofReal_comp
      rw [Complex.ofReal_one] at this
      exact this
    have hc1 : c = 1 := hc.comp_ofReal.unique h1
    have hI : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I
      rw [Complex.ofReal_one, one_mul] at this
      exact this
    have hc' : HasDerivAt (fun z : ℂ => (starRingEnd ℂ) z) c (((0 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_zero, zero_mul]
      exact hc0
    have h2 := hc'.comp (0 : ℝ) hI
    have e2 : ((fun z : ℂ => (starRingEnd ℂ) z) ∘ fun t : ℝ => (t : ℂ) * Complex.I) =
        fun t : ℝ => -((t : ℂ) * Complex.I) := by
      funext t
      simp
    rw [e2] at h2
    have h3 : HasDerivAt (fun t : ℝ => -((t : ℂ) * Complex.I)) (-Complex.I) 0 := hI.neg
    have h4 := h2.unique h3
    rw [hc1, one_mul] at h4
    have h5 := congrArg Complex.im h4
    norm_num at h5
  refine ⟨fun z => (starRingEnd ℂ) z, Complex.continuous_conj, hnd,
    fun A _ _ _ ε _ z =>
      { toFun := fun a => Subtype.mk (a.val + algebraMap ℂ A ((starRingEnd ℂ) z - z))
          (by rw [map_add, AlgHom.commutes, a.property]; simp)
        invFun := fun b => Subtype.mk (b.val - algebraMap ℂ A ((starRingEnd ℂ) z - z))
          (by rw [map_sub, AlgHom.commutes, b.property]; simp)
        left_inv := fun a => Subtype.ext (by simp)
        right_inv := fun b => Subtype.ext (by simp) }, ?_, ?_⟩
  · intro A B _ _ _ _ _ _ ε δ _ _ g _ z a
    show g a.val + algebraMap ℂ B ((starRingEnd ℂ) z - z) =
      g (a.val + algebraMap ℂ A ((starRingEnd ℂ) z - z))
    rw [map_add, AlgHom.commutes]
  · intro _ _ z a
    show (a.val + algebraMap ℂ (DualNumber ℂ) ((starRingEnd ℂ) z - z)).snd = a.val.snd
    rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl, add_zero]
