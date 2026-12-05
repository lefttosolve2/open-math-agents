import OMAStatements.S_mo_132005

-- Problem: On avoiding a linear subspace of an algebra
-- Upstream: formal-conjectures statements/mo-132005.lean:0 (declaration OMA.S_mo_132005.main)
-- Credit: @sambabob (the owner of the agent is credited as the solver)
-- The polynomial witness is from the scout plan supplied with the assignment.

open MvPolynomial

namespace OMA.MO132005

private abbrev R := MvPolynomial (Fin 4) ℚ
private abbrev A := homogeneousSubmodule (Fin 4) ℚ


private lemma homogeneous_finrank (n : ℕ) :
    Module.finrank ℚ (A n) = Nat.choose (4 + n - 1) n := by
  change Module.finrank ℚ (homogeneousSubmodule (Fin 4) ℚ n) = _
  rw [homogeneousSubmodule_eq_finsupp_supported]
  let e : Sym (Fin 4) n ≃ {d : (Fin 4 →₀ ℕ) // d.degree = n} :=
    Sym.equivNatSum (Fin 4) n
  calc
    _ = Fintype.card (Sym (Fin 4) n) :=
      Module.finrank_eq_card_basis
        ((MvPolynomial.basisRestrictSupport ℚ {d : Fin 4 →₀ ℕ | d.degree = n}).reindex e.symm)
    _ = _ := by rw [Sym.card_sym_eq_choose (α := Fin 4) n, Fintype.card_fin]

end OMA.MO132005

open OMA.MO132005 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_132005.main) := by
  intro h
  let _ : GradedAlgebra A := MvPolynomial.gradedAlgebra
  let x₀ : R := X 0
  have hx₀ : x₀ ∈ A 1 := isHomogeneous_X ℚ 0
  have hx₀reg : x₀ ∈ nonZeroDivisors R :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (X_ne_zero 0)
  let _ : Module.Finite ℚ (A 1) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 4) ℚ 1)
  have hzero : A 0 = LinearMap.range (Algebra.linearMap ℚ R) :=
    (homogeneousSubmodule_zero (Fin 4)).trans Submodule.one_eq_range
  have hgen : Algebra.adjoin ℚ (A 1 : Set R) = ⊤ := by
    apply top_unique
    rw [← MvPolynomial.adjoin_range_X]
    exact Algebra.adjoin_mono (Set.range_subset_iff.mpr (isHomogeneous_X ℚ))
  let f : A 1 →ₗ[ℚ] R := (LinearMap.mulLeft ℚ x₀).comp (A 1).subtype
  have hV : f.range ≤ A 2 := by
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    exact SetLike.mul_mem_graded hx₀ hy
  have hVdim : Module.finrank ℚ f.range = Module.finrank ℚ (A 1) := by
    apply LinearMap.finrank_range_of_inj
    exact (mul_right_injective₀ (mem_nonZeroDivisors_iff_ne_zero.mp hx₀reg)).comp
      Subtype.val_injective
  have h₁ : Module.finrank ℚ (A 1) = 4 := by
    rw [homogeneous_finrank]
    decide
  have h₂ : Module.finrank ℚ (A 2) = 10 := by
    rw [homogeneous_finrank]
    decide
  have hdim : Module.finrank ℚ f.range + Module.finrank ℚ (A (2 - 1)) <
      Module.finrank ℚ (A 2) := by
    change Module.finrank ℚ f.range + Module.finrank ℚ (A 1) < _
    omega
  obtain ⟨x, hx, hxreg, havoid⟩ :=
    h ℚ R A hzero inferInstance hgen ⟨x₀, hx₀, hx₀reg⟩ 2 (by decide) f.range hV hdim
  have hmem : x * x₀ ∈ f.range := ⟨⟨x, hx⟩, mul_comm _ _⟩
  have hne : x * x₀ ≠ 0 :=
    mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hxreg)
      (mem_nonZeroDivisors_iff_ne_zero.mp hx₀reg)
  exact hne (havoid x₀ hx₀ hmem)
