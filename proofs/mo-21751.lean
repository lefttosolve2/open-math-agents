import OMAStatements.S_mo_21751

open TensorProduct

noncomputable def opus54_phi1 : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
  Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ)

noncomputable def opus54_phi2 : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
  Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) Complex.conjAe.toAlgHom

noncomputable def opus54_P1 : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) :=
  ⟨RingHom.ker opus54_phi1.toRingHom, RingHom.ker_isPrime _⟩

noncomputable def opus54_P2 : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) :=
  ⟨RingHom.ker opus54_phi2.toRingHom, RingHom.ker_isPrime _⟩

lemma opus54_spec_field (a b : PrimeSpectrum ℂ) : a = b := by
  ext1
  rw [Ideal.eq_bot_of_prime a.asIdeal, Ideal.eq_bot_of_prime b.asIdeal]

theorem OMA.solution : type_of% @OMA.S_mo_21751.main := by
  intro hinj
  have h := @hinj opus54_P1 opus54_P2 (Prod.ext (opus54_spec_field _ _) (opus54_spec_field _ _))
  have hk : RingHom.ker opus54_phi1.toRingHom = RingHom.ker opus54_phi2.toRingHom :=
    congrArg PrimeSpectrum.asIdeal h
  set z : ℂ ⊗[ℝ] ℂ := Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I with hz
  have h1 : z ∈ RingHom.ker opus54_phi1.toRingHom := by
    rw [RingHom.mem_ker]
    simp [hz, opus54_phi1]
  rw [hk, RingHom.mem_ker] at h1
  simp [hz, opus54_phi2] at h1
