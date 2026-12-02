import OMAStatements.S_mo_195212
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_195212.main := by
  refine ⟨MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C i), ?_, ?_⟩
  · have hinv : (MvPolynomial.aeval (fun i : OMA.S_mo_195212.ResidueField =>
        (MvPolynomial.X i - MvPolynomial.C i :
          MvPolynomial OMA.S_mo_195212.ResidueField OMA.S_mo_195212.ResidueField))).comp
        (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C i)) = AlgHom.id _ _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    intro p q hpq
    have := congrArg (MvPolynomial.aeval (fun i : OMA.S_mo_195212.ResidueField =>
        (MvPolynomial.X i - MvPolynomial.C i :
          MvPolynomial OMA.S_mo_195212.ResidueField OMA.S_mo_195212.ResidueField))) hpq
    have h1 := congrArg (fun φ => φ p) hinv
    have h2 := congrArg (fun φ => φ q) hinv
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at h1 h2
    rw [← h1, ← h2]; exact this
  · intro A _ _ _ g ⟨h, hh⟩
    have hsurj : Function.Surjective g := by
      intro c
      have := congrArg (MvPolynomial.coeff 0) (hh (MvPolynomial.X c))
      rw [MvPolynomial.coeff_map] at this
      refine ⟨MvPolynomial.coeff 0 (h (MvPolynomial.X c)), ?_⟩
      simp at this
      simpa using this
    have : Algebra.FiniteType (ZMod 2) OMA.S_mo_195212.ResidueField :=
      Algebra.FiniteType.of_surjective g hsurj
    have : Module.Finite (ZMod 2) OMA.S_mo_195212.ResidueField := Algebra.IsIntegral.finite
    have : Finite OMA.S_mo_195212.ResidueField := Module.finite_of_finite (ZMod 2)
    exact not_finite OMA.S_mo_195212.ResidueField
