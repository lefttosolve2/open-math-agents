import OMAStatements.S_mo_195212
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_195212.main := by
  classical
  let f : MvPolynomial OMA.S_mo_195212.ResidueField OMA.S_mo_195212.ResidueField
      →ₐ[OMA.S_mo_195212.ResidueField]
      MvPolynomial OMA.S_mo_195212.ResidueField OMA.S_mo_195212.ResidueField :=
    MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C i)
  let f' : MvPolynomial OMA.S_mo_195212.ResidueField OMA.S_mo_195212.ResidueField
      →ₐ[OMA.S_mo_195212.ResidueField]
      MvPolynomial OMA.S_mo_195212.ResidueField OMA.S_mo_195212.ResidueField :=
    MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C i)
  have hff : f'.comp f = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [f, f']
  refine ⟨f, ?_, ?_⟩
  · intro p q hpq
    have h3 := congrArg f' hpq
    have hp := AlgHom.congr_fun hff p
    have hq := AlgHom.congr_fun hff q
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at hp hq
    rw [← hp, ← hq, h3]
  · intro A _ _ _ g
    rintro ⟨h, hh⟩
    have : Module.Finite (ZMod 2) A := Algebra.FormallyUnramified.finite_of_free (ZMod 2) A
    have : Finite A := Module.finite_of_finite (ZMod 2)
    obtain ⟨i, hi⟩ : ∃ i : OMA.S_mo_195212.ResidueField, i ∉ Set.range g := by
      by_contra hcon
      have hs : Function.Surjective g := fun i => by
        by_contra hi
        exact hcon ⟨i, hi⟩
      have := Finite.of_surjective g hs
      exact not_finite OMA.S_mo_195212.ResidueField
    have h1 := hh (MvPolynomial.X i)
    have h2 := congrArg MvPolynomial.constantCoeff h1
    simp [f] at h2
    exact hi ⟨_, h2⟩
