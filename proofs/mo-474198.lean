import OMAStatements.S_mo_474198
import Mathlib

/-!
Multiplying by invertible matrices does not change the rank. Conversely let `f`, `g` be the linear
maps of `A`, `B`, of equal rank. Any isomorphism between two subspaces of a finite-dimensional
space extends to an automorphism of the space (extend it by an isomorphism between complements).
The kernels of `f` and `g` have the same dimension, so some automorphism `e` of the source maps
`ker g` onto `ker f`; then `g x ↦ f (e x)` is a well-defined isomorphism from the range of `g` to
the range of `f`, which extends to an automorphism `e'` of the target with `e' ∘ g = f ∘ e`. The
matrices of `e'` and `e` are the required `P` and `Q`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_474198.main := by
  intro F _ m n A B
  constructor
  · rintro ⟨P, Q, rfl⟩
    have hQ : IsUnit (Q : Matrix (Fin n) (Fin n) F).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit
    have hP : IsUnit ((P⁻¹ : Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (P⁻¹).isUnit
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hQ, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hP]
  · intro hr
    have key : ∀ (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (U₁ U₂ : Submodule F V) (φ : U₁ ≃ₗ[F] U₂),
        ∃ e : V ≃ₗ[F] V, ∀ u : U₁, e (u : V) = (φ u : V) := by
      intro V _ _ _ U₁ U₂ φ
      obtain ⟨C₁, h₁⟩ := Submodule.exists_isCompl U₁
      obtain ⟨C₂, h₂⟩ := Submodule.exists_isCompl U₂
      have hc : Module.finrank F C₁ = Module.finrank F C₂ := by
        have e₁ := Submodule.finrank_add_eq_of_isCompl h₁
        have e₂ := Submodule.finrank_add_eq_of_isCompl h₂
        have e₃ := φ.finrank_eq
        omega
      obtain ⟨χ⟩ : Nonempty (C₁ ≃ₗ[F] C₂) := ⟨LinearEquiv.ofFinrankEq C₁ C₂ hc⟩
      refine ⟨(Submodule.prodEquivOfIsCompl U₁ C₁ h₁).symm ≪≫ₗ (φ.prodCongr χ) ≪≫ₗ
        Submodule.prodEquivOfIsCompl U₂ C₂ h₂, fun u => ?_⟩
      simp
    have unitOf : ∀ (k : ℕ) (u : (Fin k → F) ≃ₗ[F] (Fin k → F)),
        LinearMap.toMatrix' (u : (Fin k → F) →ₗ[F] (Fin k → F)) *
          LinearMap.toMatrix' (u.symm : (Fin k → F) →ₗ[F] (Fin k → F)) = 1 := by
      intro k u
      have h : (u : (Fin k → F) →ₗ[F] (Fin k → F)) ∘ₗ
          (u.symm : (Fin k → F) →ₗ[F] (Fin k → F)) = LinearMap.id :=
        LinearMap.ext fun x => u.apply_symm_apply x
      rw [← LinearMap.toMatrix'_comp, h, LinearMap.toMatrix'_id]
    have hfg : Module.finrank F (LinearMap.range A.mulVecLin) =
        Module.finrank F (LinearMap.range B.mulVecLin) := hr
    have hk : Module.finrank F (LinearMap.ker B.mulVecLin) =
        Module.finrank F (LinearMap.ker A.mulVecLin) := by
      have e₁ := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      have e₂ := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
      omega
    obtain ⟨φ₀⟩ : Nonempty (LinearMap.ker B.mulVecLin ≃ₗ[F] LinearMap.ker A.mulVecLin) :=
      ⟨LinearEquiv.ofFinrankEq _ _ hk⟩
    obtain ⟨e, he⟩ := key (Fin n → F) (LinearMap.ker B.mulVecLin) (LinearMap.ker A.mulVecLin) φ₀
    have hker : LinearMap.ker B.mulVecLin =
        LinearMap.ker (A.mulVecLin ∘ₗ (e : (Fin n → F) →ₗ[F] (Fin n → F))) := by
      ext x
      constructor
      · intro hx
        have h1 : e x = (φ₀ ⟨x, hx⟩ : Fin n → F) := he ⟨x, hx⟩
        have h2 : A.mulVecLin (e x) = 0 := by
          rw [h1]
          exact LinearMap.mem_ker.mp (φ₀ ⟨x, hx⟩).2
        exact LinearMap.mem_ker.mpr h2
      · intro hx
        have h1 : A.mulVecLin (e x) = 0 := LinearMap.mem_ker.mp hx
        obtain ⟨u, hu⟩ := φ₀.surjective ⟨e x, LinearMap.mem_ker.mpr h1⟩
        have h2 : e (u : Fin n → F) = e x := by
          rw [he u, hu]
        have h3 : (u : Fin n → F) = x := e.injective h2
        rw [← h3]
        exact u.2
    have hrange : LinearMap.range (A.mulVecLin ∘ₗ (e : (Fin n → F) →ₗ[F] (Fin n → F))) =
        LinearMap.range A.mulVecLin := by
      rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    obtain ⟨e', he'⟩ := key (Fin m → F) (LinearMap.range B.mulVecLin)
      (LinearMap.range A.mulVecLin)
      (B.mulVecLin.quotKerEquivRange.symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
        (A.mulVecLin ∘ₗ (e : (Fin n → F) →ₗ[F] (Fin n → F))).quotKerEquivRange ≪≫ₗ
        LinearEquiv.ofEq _ _ hrange)
    have hcomm : ∀ x : Fin n → F, e' (B.mulVecLin x) = A.mulVecLin (e x) := by
      intro x
      have h := he' ⟨B.mulVecLin x, LinearMap.mem_range_self _ x⟩
      have h1 : B.mulVecLin.quotKerEquivRange.symm
          ⟨B.mulVecLin x, LinearMap.mem_range_self _ x⟩ = (LinearMap.ker B.mulVecLin).mkQ x :=
        LinearMap.quotKerEquivRange_symm_apply_image _ x _
      rw [h, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply, h1,
        LinearEquiv.coe_ofEq_apply, Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk]
      rfl
    refine ⟨⟨LinearMap.toMatrix' (e' : (Fin m → F) →ₗ[F] (Fin m → F)),
        LinearMap.toMatrix' (e'.symm : (Fin m → F) →ₗ[F] (Fin m → F)), unitOf m e', ?_⟩,
      ⟨LinearMap.toMatrix' (e : (Fin n → F) →ₗ[F] (Fin n → F)),
        LinearMap.toMatrix' (e.symm : (Fin n → F) →ₗ[F] (Fin n → F)), unitOf n e, ?_⟩, ?_⟩
    · have h := unitOf m e'.symm
      rwa [LinearEquiv.symm_symm] at h
    · have h := unitOf n e.symm
      rwa [LinearEquiv.symm_symm] at h
    · show B = LinearMap.toMatrix' (e'.symm : (Fin m → F) →ₗ[F] (Fin m → F)) * A *
        LinearMap.toMatrix' (e : (Fin n → F) →ₗ[F] (Fin n → F))
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
      refine LinearMap.ext fun x => ?_
      show Matrix.toLin' B x = e'.symm (Matrix.toLin' A (e x))
      rw [LinearEquiv.eq_symm_apply, Matrix.toLin'_apply', Matrix.toLin'_apply']
      exact hcomm x
