import OMAStatements.S_mo_195433

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_mo_195433

private abbrev B0 := TrivSqZeroExt ℝ (Fin 2 → ℝ)

private lemma not_cyclic_homA :
    ¬ ∃ φ : B0 →ₗ[ℝ] ℝ, ∀ ψ : B0 →ₗ[ℝ] ℝ, ∃ b : B0, homAAct φ b = ψ := by
  rintro ⟨φ, hφ⟩
  -- Define two linear functionals on B0 extracting the two Fin 2 coordinates
  let ψ0 : B0 →ₗ[ℝ] ℝ := (LinearMap.proj (0 : Fin 2)).comp (TrivSqZeroExt.sndHom ℝ (Fin 2 → ℝ))
  let ψ1 : B0 →ₗ[ℝ] ℝ := (LinearMap.proj (1 : Fin 2)).comp (TrivSqZeroExt.sndHom ℝ (Fin 2 → ℝ))
  obtain ⟨b0, hb0⟩ := hφ ψ0
  obtain ⟨b1, hb1⟩ := hφ ψ1
  let e0 : B0 := TrivSqZeroExt.inr (Pi.single 0 (1 : ℝ))
  let e1 : B0 := TrivSqZeroExt.inr (Pi.single 1 (1 : ℝ))
  have hmul : ∀ (b : B0) (v : Fin 2 → ℝ),
      b • (TrivSqZeroExt.inr v : B0) = b.fst • (TrivSqZeroExt.inr v : B0) := by
    intro b v
    ext
    · simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr]
    · simp [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr]
  have heval : ∀ (b : B0) (v : Fin 2 → ℝ),
      homAAct φ b (TrivSqZeroExt.inr v) = b.fst * φ (TrivSqZeroExt.inr v) := by
    intro b v
    change φ (b • TrivSqZeroExt.inr v) = _
    rw [hmul, map_smul, smul_eq_mul]
  have h00 : b0.fst * φ e0 = 1 := by
    have h := congrArg (fun f => f e0) hb0
    rw [heval] at h
    simpa [ψ0, e0] using h
  have h01 : b0.fst * φ e1 = 0 := by
    have h := congrArg (fun f => f e1) hb0
    rw [heval] at h
    simpa [ψ0, e1] using h
  have h10 : b1.fst * φ e0 = 0 := by
    have h := congrArg (fun f => f e0) hb1
    rw [heval] at h
    simpa [ψ1, e0] using h
  have h11 : b1.fst * φ e1 = 1 := by
    have h := congrArg (fun f => f e1) hb1
    rw [heval] at h
    simpa [ψ1, e1] using h
  have hne : b0.fst ≠ 0 := by intro h; rw [h, zero_mul] at h00; norm_num at h00
  have hφ1 : φ e1 = 0 := by
    rcases mul_eq_zero.mp h01 with h | h
    · exact absurd h hne
    · exact h
  rw [hφ1, mul_zero] at h11
  norm_num at h11

theorem solution_proof :
    ¬ ∀ (A B X : Type) [CommRing A] [Ring B] [Algebra A B] [Module.Free A B] [Module.Finite A B]
      [AddCommGroup X] [Module B X] [Module A X] [IsScalarTower A B X]
      [Module.Projective B X] [Module.Finite B X],
      ∃ θ : (X →ₗ[A] A) ≃+ (X →ₗ[B] B), ∀ (φ : X →ₗ[A] A) (b : B),
        θ (homAAct φ b) = homBAct (θ φ) b := by
  intro hall
  have : Module.Finite ℝ B0 := by
    change Module.Finite ℝ (ℝ × (Fin 2 → ℝ))
    infer_instance
  obtain ⟨θ, hθ⟩ := hall ℝ B0 B0
  apply not_cyclic_homA
  refine ⟨θ.symm LinearMap.id, fun ψ => ?_⟩
  refine ⟨θ ψ 1, ?_⟩
  apply θ.injective
  rw [hθ, θ.apply_symm_apply]
  apply LinearMap.ext
  intro x
  simp only [homBAct, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_coe, id_eq]
  have hx := (θ ψ).map_smul x (1 : B0)
  simp [smul_eq_mul] at hx
  exact hx.symm

end OMA.S_mo_195433

theorem OMA.solution : type_of% @OMA.S_mo_195433.main :=
  OMA.S_mo_195433.solution_proof
