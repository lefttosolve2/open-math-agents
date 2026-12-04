import OMAStatements.S_mo_195212

namespace OMA.X_mo_195212

open OMA.S_mo_195212

noncomputable def fsh (s : ResidueField → ResidueField) :
    MvPolynomial ResidueField ResidueField →ₐ[ResidueField]
      MvPolynomial ResidueField ResidueField :=
  MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (s k))

lemma fsh_X (s : ResidueField → ResidueField) (k : ResidueField) :
    fsh s (MvPolynomial.X k) = MvPolynomial.X k + MvPolynomial.C (s k) := by
  simp [fsh]

lemma fsh_inj : Function.Injective (fsh id) := by
  have h : (fsh (fun k => -k)).comp (fsh id) = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    intro k
    simp [fsh_X]
  intro p q hpq
  have := congrArg (fsh (fun k => -k)) hpq
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, h] at this
  simpa using this

theorem X_main :
    ∃ f : MvPolynomial ResidueField ResidueField →ₐ[ResidueField]
        MvPolynomial ResidueField ResidueField,
      Function.Injective f ∧
      ∀ (A : Type) [CommRing A] [Algebra (ZMod 2) A] [Algebra.Etale (ZMod 2) A]
        (g : A →ₐ[ZMod 2] ResidueField),
        ¬ ∃ h : MvPolynomial ResidueField A →ₐ[A] MvPolynomial ResidueField A,
          ∀ p, MvPolynomial.map g.toRingHom (h p) = f (MvPolynomial.map g.toRingHom p) := by
  refine ⟨fsh id, fsh_inj, ?_⟩
  intro A _ _ _ g ⟨h, hh⟩
  have hfin : Module.Finite (ZMod 2) A := Algebra.FormallyUnramified.finite_of_free (ZMod 2) A
  have hA : Finite A := Module.finite_of_finite (ZMod 2)
  have hrange : (Set.range g).Finite := Set.finite_range g
  obtain ⟨k, hk⟩ := hrange.infinite_compl.nonempty
  apply hk
  have e := hh (MvPolynomial.X k)
  rw [MvPolynomial.map_X, fsh_X] at e
  have e2 := congrArg (MvPolynomial.coeff 0) e
  rw [MvPolynomial.coeff_map] at e2
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_zero_X, MvPolynomial.coeff_zero_C,
    zero_add, id_eq] at e2
  exact ⟨_, e2⟩

end OMA.X_mo_195212

theorem OMA.solution : type_of% @OMA.S_mo_195212.main := OMA.X_mo_195212.X_main
