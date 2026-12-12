import OMAStatements.S_mo_320540

namespace OMA.R_mo_320540_R1

open OMA.S_mo_320540 NormedSpace
open scoped Matrix

variable {L ι : Type} [LieRing L] [LieAlgebra ℂ L] [Fintype ι] [DecidableEq ι]

private noncomputable def expMatrix (b : Module.Basis ι ℂ L) (y : L) : Matrix ι ι ℂ :=
  exp (LinearMap.toMatrix b b (LieAlgebra.ad ℂ L y))

private noncomputable def expLin (b : Module.Basis ι ℂ L) (y : L) : L →ₗ[ℂ] L :=
  Matrix.toLin b b (expMatrix b y)

private theorem matrixApply (b : Module.Basis ι ℂ L) (f : L →ₗ[ℂ] L) (x : L) :
    b.equivFun.symm (LinearMap.toMatrix b b f *ᵥ b.equivFun x) = f x := by
  change Matrix.toLin b b (LinearMap.toMatrix b b f) x = f x
  rw [Matrix.toLin_toMatrix]

private theorem linApply (b : Module.Basis ι ℂ L) (y x : L) :
    expLin b y x = expAd b y x := rfl

private theorem expLinBijective (b : Module.Basis ι ℂ L) (y : L) :
    Function.Bijective (expLin b y) := by
  have hu : IsUnit (expMatrix b y) := Matrix.isUnit_exp _
  have h : IsUnit (expLin b y) := hu.map (Matrix.toLinAlgEquiv b).toRingHom
  obtain ⟨u, hu⟩ := h
  have left : Function.LeftInverse (↑u⁻¹ : Module.End ℂ L) (expLin b y) := by
    intro z
    rw [← hu, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
  have right : Function.RightInverse (↑u⁻¹ : Module.End ℂ L) (expLin b y) := by
    intro z
    rw [← hu, ← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]
  exact ⟨left.injective, right.surjective⟩

/-- The exponential of an inner derivation preserves the Lie bracket. -/
def H1 : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] (ι : Type) [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ L) (y x z : L),
    expAd b y ⁅x, z⁆ = ⁅expAd b y x, expAd b y z⁆

/-- A regular semisimple stabilizer coset contains a semisimple inner automorphism. -/
def H2 : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] [Module.Free ℂ L]
    [LieAlgebra.IsSemisimple ℂ L] (ι : Type) [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ L) (x : L),
    LieAlgebra.IsRegular ℂ x → (LieAlgebra.ad ℂ L x).IsSemisimple →
      ∀ φ : L ≃ₗ⁅ℂ⁆ L, IsInIdentityComponent b φ →
        ∃ s : L ≃ₗ⁅ℂ⁆ L, s x = x ∧ IsInIdentityComponent b (s.trans φ) ∧
          Module.End.IsSemisimple (s.trans φ).toLinearEquiv.toLinearMap

/-- A semisimple inner automorphism has an adjoint logarithm. -/
def H3 : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] [Module.Free ℂ L]
    [LieAlgebra.IsSemisimple ℂ L] (ι : Type) [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ L) (φ : L ≃ₗ⁅ℂ⁆ L),
    IsInIdentityComponent b φ → Module.End.IsSemisimple φ.toLinearEquiv.toLinearMap →
      ∃ y : L, expMatrix b y = LinearMap.toMatrix b b φ.toLinearEquiv.toLinearMap

section

private noncomputable def expEquiv (hBracket : H1) (b : Module.Basis ι ℂ L)
    (y : L) : L ≃ₗ⁅ℂ⁆ L :=
  LieEquiv.ofBijective
    { expLin b y with
      map_lie' := fun {x z} => hBracket L ι b y x z }
    (expLinBijective b y)

private theorem expEquivMatrix (hBracket : H1) (b : Module.Basis ι ℂ L) (y : L) :
    LinearMap.toMatrix b b (expEquiv hBracket b y).toLinearEquiv.toLinearMap = expMatrix b y :=
  LinearMap.toMatrix_toLin b b _

private theorem expInIdentity (hBracket : H1) (b : Module.Basis ι ℂ L) (y : L) :
    IsInIdentityComponent b (expEquiv hBracket b y) := by
  refine ⟨fun t : ℝ => expEquiv hBracket b ((t : ℂ) • y), ?_, ?_, ?_⟩
  · simp only [expEquivMatrix, expMatrix, map_smul]
    open scoped Matrix.Norms.Operator in
    exact exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
  · ext x
    change expAd b ((↑(0 : ℝ) : ℂ) • y) x = x
    simp [expAd]
  · simp

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_320540.main := by
  intro h1 h2 h3 L _ _ _ _ _ x hx hs ι _ _ b
  ext z
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨s, hsx, hpath, hss⟩ := h2 L ι b x hx hs φ hφ
    obtain ⟨y, hy⟩ := h3 L ι b (s.trans φ) hpath hss
    refine ⟨y, ?_⟩
    change b.equivFun.symm (expMatrix b y *ᵥ b.equivFun x) = φ x
    rw [hy, matrixApply]
    change φ (s x) = φ x
    rw [hsx]
  · rintro ⟨y, rfl⟩
    exact ⟨expEquiv h1 b y, expInIdentity h1 b y, linApply b y x⟩

end OMA.R_mo_320540_R1
