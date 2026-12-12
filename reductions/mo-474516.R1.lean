import OMAStatements.S_mo_474516

-- Reduction mo-474516.R1 of Homological criterion for finite generation
-- Credit: @para1lel
-- Test the homology assumption on cyclic quotients of the group ring.

namespace OMA.R_mo_474516_R1

/-- The coinvariants of a left ideal in the augmentation kernel are recovered
from degree-one homology of its cyclic quotient by the connecting homomorphism. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (I : Submodule (MonoidAlgebra ℤ G) (MonoidAlgebra ℤ G)),
    (∀ x : I, MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ) x.1 = 0) →
    Nonempty (groupHomology (Rep.of (Representation.ofModule' (k := ℤ) (G := G)
      (MonoidAlgebra ℤ G ⧸ I))) 1 ≃ₗ[ℤ]
        (Representation.ofModule' (k := ℤ) (G := G) I).Coinvariants)

/-- Failure of finite generation is detected by the coinvariants of some left
ideal in the augmentation kernel. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], ¬ Group.FG G →
    ∃ I : Submodule (MonoidAlgebra ℤ G) (MonoidAlgebra ℤ G),
      (∀ x : I, MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ) x.1 = 0) ∧
      ¬ Module.Finite ℤ (Representation.ofModule' (k := ℤ) (G := G) I).Coinvariants

theorem main : H1 → H2 → type_of% @OMA.S_mo_474516.main := by
  classical
  intro h₁ h₂ G _ h
  by_contra hG
  obtain ⟨I, hI, hInfinite⟩ := h₂ G hG
  let R := MonoidAlgebra ℤ G
  let M := R ⧸ I
  let ρ := Representation.ofModule' (k := ℤ) (G := G) M
  have : Module.Finite R M := Module.Finite.of_surjective I.mkQ I.mkQ_surjective
  have e : ρ.asModule ≃ₗ[R] M :=
    { ρ.asModuleEquiv.toAddEquiv with
      map_smul' := by
        intro r x
        change ρ.asModuleEquiv (r • x) = r • ρ.asModuleEquiv x
        rw [Representation.asModuleEquiv_map_smul]
        simp only [ρ, Representation.asAlgebraHom_def, Representation.ofModule',
          Equiv.apply_symm_apply, Algebra.lsmul_apply] }
  have hρ : Module.Finite R ρ.asModule := Module.Finite.equiv e.symm
  have : Module.Finite ℤ (groupHomology (Rep.of ρ) 1) := h _ ρ hρ
  obtain ⟨iso⟩ := h₁ G I hI
  exact hInfinite (Module.Finite.equiv iso)

end OMA.R_mo_474516_R1
