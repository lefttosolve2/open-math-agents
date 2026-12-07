import OMAReductions.R_mo_55007_R1

open OMA.S_mo_55007

private def permAddEquiv (M k : ℕ) (σ : Equiv.Perm (Fin k)) :
    (Fin k → ZMod M) ≃+ (Fin k → ZMod M) where
  toFun a := a ∘ σ.symm
  invFun a := a ∘ σ
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp
  map_add' _ _ := rfl

private lemma antisym_domCongr {M k : ℕ} {f : R M k} (hf : Antisym M k f)
    (σ : Equiv.Perm (Fin k)) :
    AddMonoidAlgebra.domCongr ℂ ℂ (permAddEquiv M k σ) f =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • f := by
  apply AddMonoidAlgebra.ext
  ext a
  simp [permAddEquiv, hf σ a]

theorem OMA.solution : OMA.R_mo_55007_R1.H2 := by
  intro M k f g h hf hg hh σ a
  let Φ := AddMonoidAlgebra.domCongr ℂ ℂ (permAddEquiv M k σ)
  have hs3 : ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]
  have hΦ : Φ (f * g * h) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • (f * g * h) := by
    rw [map_mul, map_mul, antisym_domCongr hf σ, antisym_domCongr hg σ, antisym_domCongr hh σ]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hs3]
  have heval := congrArg (fun u : R M k => u.coeff a) hΦ
  dsimp only [Φ] at heval
  rw [AddMonoidAlgebra.coeff_domCongr] at heval
  simpa [permAddEquiv] using heval
