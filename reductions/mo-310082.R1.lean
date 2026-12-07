import OMAStatements.S_mo_310082

-- Reduction mo-310082.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_310082_R1

open OMA.S_mo_310082

def H1 : Prop := ∀ {V S : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [AddCommGroup S] [Module ℝ S] [Nontrivial V] [Nontrivial S]
      [FiniteDimensional ℝ V] {I : Type*} [Fintype I]
      {J : Type*} [Fintype J], (e : OrthonormalBasis I ℝ V) → (f : OrthonormalBasis J ℝ V) →
      (c : V →ₗ[ℝ] Module.End ℝ S) → (R : V →ₗ[ℝ] V) →
      (symm : ∀ x y, inner ℝ (R x) y = inner ℝ x (R y)) →
      (cliff : ∀ v, c v * c v = (-‖v‖ ^ 2 : ℝ) • (1 : Module.End ℝ S)) →
      (∀ P : V →ₗ[ℝ] S, dr e c R P = dr f c R P)

def H2 : Prop := ∀ {V S : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [AddCommGroup S] [Module ℝ S] [Nontrivial V] [Nontrivial S]
      [FiniteDimensional ℝ V] {I : Type*} [Fintype I]
      {J : Type*} [Fintype J], (∀ (a : ℝ), R = a • LinearMap.id → ∀ P : V →ₗ[ℝ] S,
        dr e c R P = (2*a) • ∑ i, c (e i) (P (e i)))

def H3 : Prop := ∀ {V S : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [AddCommGroup S] [Module ℝ S] [Nontrivial V] [Nontrivial S]
      [FiniteDimensional ℝ V] {I : Type*} [Fintype I]
      {J : Type*} [Fintype J], (∀ ξ s, dr e c R (fun v => inner ℝ v ξ • s) = ((2 : ℝ) • c (R ξ)) s)

def H4 : Prop := ∀ {V S : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [AddCommGroup S] [Module ℝ S] [Nontrivial V] [Nontrivial S]
      [FiniteDimensional ℝ V] {I : Type*} [Fintype I]
      {J : Type*} [Fintype J], (∀ ξ, ((2 : ℝ) • c (R ξ)) * ((2 : ℝ) • c (R ξ)) =
        (-4 * ‖R ξ‖ ^ 2 : ℝ) • (1 : Module.End ℝ S)) ∧ ((∀ ξ ≠ 0, IsUnit ((2 : ℝ) • c (R ξ))) ↔ Function.Bijective R)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_310082.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_310082_R1
