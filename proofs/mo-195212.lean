import OMAStatements.S_mo_195212
open OMA.S_mo_195212
namespace OMAAux_S_mo_195212

theorem main_aux :
    ∃ f : MvPolynomial ResidueField ResidueField →ₐ[ResidueField]
        MvPolynomial ResidueField ResidueField,
      Function.Injective f ∧
      ∀ (A : Type) [CommRing A] [Algebra (ZMod 2) A] [Algebra.Etale (ZMod 2) A]
        (g : A →ₐ[ZMod 2] ResidueField),
        ¬ ∃ h : MvPolynomial ResidueField A →ₐ[A] MvPolynomial ResidueField A,
          ∀ p, MvPolynomial.map g.toRingHom (h p) = f (MvPolynomial.map g.toRingHom p)  := by
  classical
  let R := OMA.S_mo_195212.ResidueField
  let c : R → R := fun a => if a = 0 then 1 else a
  have c0 : ∀ a, c a ≠ 0 := by
    intro a
    simp only [c]
    split_ifs with h
    · exact one_ne_zero
    · exact h
  let f : MvPolynomial R R →ₐ[R] MvPolynomial R R :=
    MvPolynomial.aeval fun a => MvPolynomial.C (c a) * MvPolynomial.X a
  let f' : MvPolynomial R R →ₐ[R] MvPolynomial R R :=
    MvPolynomial.aeval fun a => MvPolynomial.C (c a)⁻¹ * MvPolynomial.X a
  have inv : f'.comp f = AlgHom.id R _ := by
    refine MvPolynomial.algHom_ext fun a => ?_
    simp only [f, f', AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C, AlgHom.id_apply,
      MvPolynomial.algebraMap_eq]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (c0 a), map_one, one_mul]
  refine ⟨f, Function.LeftInverse.injective (g := f') (fun x => DFunLike.congr_fun inv x), ?_⟩
  intro A _ _ _ g
  rintro ⟨h, hh⟩
  have : Module.Finite (ZMod 2) A := Algebra.FormallyUnramified.finite_of_free (ZMod 2) A
  have : Finite A := Module.finite_of_finite (ZMod 2)
  have fin : (Set.range g).Finite := Set.finite_range g
  have all : ∀ a : R, c a ∈ Set.range g := by
    intro a
    have e := hh (MvPolynomial.X a)
    rw [MvPolynomial.map_X] at e
    have fx : f (MvPolynomial.X a) = MvPolynomial.C (c a) * MvPolynomial.X a := MvPolynomial.aeval_X _ _
    rw [fx] at e
    have := congrArg (MvPolynomial.coeff (Finsupp.single a 1)) e
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_pos rfl, mul_one] at this
    exact ⟨_, this⟩
  have : Infinite R := inferInstance
  apply Set.infinite_univ (α := R)
  refine (fin.insert 0).subset fun a _ => ?_
  rcases eq_or_ne a 0 with h0 | h0
  · exact Or.inl h0
  · right
    have := all a
    simpa only [c, if_neg h0] using this
end OMAAux_S_mo_195212

theorem OMA.solution : type_of% @OMA.S_mo_195212.main := by exact @OMAAux_S_mo_195212.main_aux
