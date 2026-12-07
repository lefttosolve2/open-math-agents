import OMAStatements.S_mo_497796

-- Reduction mo-497796.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_497796_R1

open OMA.S_mo_497796

def H1 : Prop := ∀ {K P M W H BC U V : Type*} [Field K]
    [AddCommGroup P] [Module K P] [AddCommGroup M] [Module K M]
    [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
    [AddCommGroup BC] [Module K BC] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K H] [FiniteDimensional K BC]
    [FiniteDimensional K U] [FiniteDimensional K V]
    (conjDim : Module.finrank K U = Module.finrank K V)
    (q : P →ₗ[K] U × V) (hq : Function.Surjective q)
    (D : P →ₗ[K] W) (L : M →ₗ[K] W)
    (boundary : q.ker ≤ L.range.comap D)
    (i : BC →ₗ[K] H) (π : H →ₗ[K] U × V) (pure : i.range = π.ker)
    (liftable : ∀ y, y ∈ π.range ↔ ∃ p, q p = y ∧ D p ∈ L.range), (∃ δ : U × V →ₗ[K] W ⧸ L.range, (∀ p, δ (q p) = L.range.mkQ (D p)) ∧ δ.ker = π.range)

def H2 : Prop := ∀ {K P M W H BC U V : Type*} [Field K]
    [AddCommGroup P] [Module K P] [AddCommGroup M] [Module K M]
    [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
    [AddCommGroup BC] [Module K BC] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K H] [FiniteDimensional K BC]
    [FiniteDimensional K U] [FiniteDimensional K V]
    (conjDim : Module.finrank K U = Module.finrank K V)
    (q : P →ₗ[K] U × V) (hq : Function.Surjective q)
    (D : P →ₗ[K] W) (L : M →ₗ[K] W)
    (boundary : q.ker ≤ L.range.comap D)
    (i : BC →ₗ[K] H) (π : H →ₗ[K] U × V) (pure : i.range = π.ker)
    (liftable : ∀ y, y ∈ π.range ↔ ∃ p, q p = y ∧ D p ∈ L.range), Module.finrank K H ≤ Module.finrank K π.ker + 2 * Module.finrank K V

def H3 : Prop := ∀ {K P M W H BC U V : Type*} [Field K]
    [AddCommGroup P] [Module K P] [AddCommGroup M] [Module K M]
    [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
    [AddCommGroup BC] [Module K BC] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K H] [FiniteDimensional K BC]
    [FiniteDimensional K U] [FiniteDimensional K V]
    (conjDim : Module.finrank K U = Module.finrank K V)
    (q : P →ₗ[K] U × V) (hq : Function.Surjective q)
    (D : P →ₗ[K] W) (L : M →ₗ[K] W)
    (boundary : q.ker ≤ L.range.comap D)
    (i : BC →ₗ[K] H) (π : H →ₗ[K] U × V) (pure : i.range = π.ker)
    (liftable : ∀ y, y ∈ π.range ↔ ∃ p, q p = y ∧ D p ∈ L.range), (Module.finrank K π.ker + 2 * Module.finrank K V = Module.finrank K H ↔ D.range ≤ L.range)

def H4 : Prop := ∀ {K P M W H BC U V : Type*} [Field K]
    [AddCommGroup P] [Module K P] [AddCommGroup M] [Module K M]
    [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
    [AddCommGroup BC] [Module K BC] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K H] [FiniteDimensional K BC]
    [FiniteDimensional K U] [FiniteDimensional K V]
    (conjDim : Module.finrank K U = Module.finrank K V)
    (q : P →ₗ[K] U × V) (hq : Function.Surjective q)
    (D : P →ₗ[K] W) (L : M →ₗ[K] W)
    (boundary : q.ker ≤ L.range.comap D)
    (i : BC →ₗ[K] H) (π : H →ₗ[K] U × V) (pure : i.range = π.ker)
    (liftable : ∀ y, y ∈ π.range ↔ ∃ p, q p = y ∧ D p ∈ L.range), Module.finrank K H ≤ Module.finrank K BC + 2 * Module.finrank K V ∧ (Module.finrank K BC + 2 * Module.finrank K V = Module.finrank K H ↔
      Function.Injective i ∧ D.range ≤ L.range)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_497796.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_497796_R1
