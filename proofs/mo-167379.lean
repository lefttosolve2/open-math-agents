import OMAStatements.S_mo_167379
import Mathlib

open Matrix

theorem OMA.lift167379 {V W : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] (f g : V →ₗ[ℝ] W)
    (h : LinearMap.range f = LinearMap.range g) : ∃ φ : V ≃ₗ[ℝ] V, ∀ v, f (φ v) = g v := by
  have hk : Module.finrank ℝ (LinearMap.ker g) = Module.finrank ℝ (LinearMap.ker f) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := LinearMap.finrank_range_add_finrank_ker g
    rw [h] at h1
    omega
  obtain ⟨e1⟩ : Nonempty (LinearMap.ker g ≃ₗ[ℝ] LinearMap.ker f) :=
    ⟨LinearEquiv.ofFinrankEq _ _ hk⟩
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.ker g).subtype
    (Submodule.ker_subtype _)
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  have hmem : ∀ v, g v ∈ LinearMap.range f := fun v => h ▸ LinearMap.mem_range_self g v
  have hfs : ∀ w : LinearMap.range f, f (s w) = w.1 := by
    intro w
    have h1 := congrArg (fun F : LinearMap.range f →ₗ[ℝ] LinearMap.range f => (F w).1) hs
    simpa using h1
  obtain ⟨φl, hφl⟩ : ∃ φl : V →ₗ[ℝ] V, ∀ v, φl v
      = ((e1 (π v) : LinearMap.ker f) : V) + s (g.codRestrict (LinearMap.range f) hmem v) :=
    ⟨(LinearMap.ker f).subtype ∘ₗ e1.toLinearMap ∘ₗ π
      + s ∘ₗ g.codRestrict (LinearMap.range f) hmem, fun v => rfl⟩
  have hf : ∀ v, f (φl v) = g v := by
    intro v
    rw [hφl, map_add, hfs, LinearMap.mem_ker.1 (e1 (π v)).2, zero_add]
    rfl
  have hinj : Function.Injective φl := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hgv : g v = 0 := by rw [← hf v, hv, map_zero]
    have hπv : π v = ⟨v, hgv⟩ := by
      have h1 := congrArg (fun F : LinearMap.ker g →ₗ[ℝ] LinearMap.ker g => F ⟨v, hgv⟩) hπ
      simpa using h1
    have hs0 : s (g.codRestrict (LinearMap.range f) hmem v) = 0 := by
      have h1 : g.codRestrict (LinearMap.range f) hmem v = 0 := Subtype.ext hgv
      rw [h1, map_zero]
    rw [hφl, hs0, add_zero] at hv
    have h3 : e1 (π v) = 0 := Subtype.ext hv
    have h4 : π v = 0 := e1.map_eq_zero_iff.1 h3
    rw [hπv] at h4
    exact congrArg Subtype.val h4
  refine ⟨LinearEquiv.ofInjectiveEndo φl hinj, fun v => ?_⟩
  rw [LinearEquiv.coe_ofInjectiveEndo]
  exact hf v

theorem OMA.solution : type_of% @OMA.S_mo_167379.main := by
  intro m n M edge
  constructor
  · rintro ⟨P, hP, hedge⟩
    refine ⟨(P * M).row, hedge, ?_⟩
    rw [← _root_.range_vecMulLinear, ← _root_.range_vecMulLinear]
    have hdet := (Matrix.isUnit_iff_isUnit_det P).1 hP
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact ⟨v ᵥ* P, by
        rw [Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul]⟩
    · rintro _ ⟨v, rfl⟩
      refine ⟨v ᵥ* P⁻¹, ?_⟩
      rw [Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul,
        ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hdet, Matrix.one_mul]
  · rintro ⟨rows, hedge, hspan⟩
    have hrange : LinearMap.range M.vecMulLinear
        = LinearMap.range (Matrix.of rows).vecMulLinear := by
      rw [_root_.range_vecMulLinear, _root_.range_vecMulLinear]
      exact hspan.symm
    obtain ⟨φ, hφ⟩ := OMA.lift167379 M.vecMulLinear (Matrix.of rows).vecMulLinear hrange
    have hPM : (LinearMap.toMatrix' (φ : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)))ᵀ * M
        = Matrix.of rows := by
      ext i j
      have h1 : ((φ : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Pi.single i 1)) ᵥ* M
          = Pi.single i (1 : ℝ) ᵥ* Matrix.of rows := hφ (Pi.single i 1)
      have h2 : Pi.single i (1 : ℝ) ᵥ*
          ((LinearMap.toMatrix' (φ : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)))ᵀ * M)
          = Pi.single i (1 : ℝ) ᵥ* Matrix.of rows := by
        rw [← Matrix.vecMul_vecMul, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
        exact h1
      rw [Matrix.single_one_vecMul, Matrix.single_one_vecMul] at h2
      exact congrFun h2 j
    refine ⟨(LinearMap.toMatrix' (φ : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)))ᵀ, ?_, ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, LinearMap.det_toMatrix']
      exact LinearEquiv.isUnit_det' φ
    · intro i j
      rw [hPM]
      exact hedge i j
