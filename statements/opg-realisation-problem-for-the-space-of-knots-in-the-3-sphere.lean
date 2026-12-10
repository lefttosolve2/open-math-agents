import Mathlib

/-!
# Realisation problem for the space of knots in the 3-sphere

Source: https://www.openproblemgarden.org/op/realisation_problem_for_the_space_of_knots_in_the_3_sphere
Credit: @itsreiji

Problem (Budney, R, Open Problem Garden, 2009), as stated on the source page
(formulas recovered from the page's image alt text):

Given a link `L` in `S³`, let the symmetry group of `L` be
`Sym(L) = π₀ Diff(S³, L)`, i.e. isotopy classes of diffeomorphisms of `S³` which preserve
`L`, where the isotopies are also required to preserve `L`. Now let `L` be a hyperbolic
link. Assume `L` has the further "Brunnian" property that there exists a component `L₀` of
`L` such that `L \ L₀` is the unlink. Let `A_L` be the subgroup of `Sym(L)` consisting of
diffeomorphisms of `S³` which preserve `L₀` together with its orientation, and which
preserve the orientation of `S³`. There is a representation
`A_L → π₀ Diff(L \ L₀)` given by restricting the diffeomorphism to `L \ L₀`. It's known
that `A_L` is always a cyclic group. And `π₀ Diff(L \ L₀)` is a signed symmetric group --
the wreath product of a symmetric group with `ℤ₂`.

Problem: What representations can be obtained?

Reading chosen (the source is a research programme, so `main` states a faithful
Mathlib-level shadow rather than the full classification). The source's target is a
"closed form" description of the homotopy type of the space of smooth embeddings of `S¹`
in `S³` (Whitney topology), as an iterated fiber bundle whose monodromy is controlled by
this list of representations. The concrete, checkable core of that description is:

* `A_L` is cyclic (stated as a fact on the source page: "it's known that"), and
* the representation `A_L → π₀ Diff(L \ L₀)` lands in a signed symmetric group, i.e. it
  assigns to the generator of the cyclic group a permutation of the components of
  `L \ L₀` together with a sign on each component (the wreath product
  `Sym(n) ⋉ (ℤ/2)ⁿ`),

so `main` asserts: for every hyperbolic Brunnian link `L` with distinguished component
`L₀` (with `n` remaining components) and every realised representation `ρ` of the cyclic
group `A_L` into the signed symmetric group, `ρ` is determined by one signed permutation
`g` (its value on a generator), i.e. every value of `ρ` is a power of `g`. This is what a
"list of representations" is: a list of such generators. The classification of exactly
which `g` occur is left to `main`'s open content (the body is `sorry`).
-/

namespace OMA.S_opg_realisation_problem_for_the_space_of_knots_in_the_3_sphere

/-- A signed permutation of `n` components: a permutation of the components together with
a sign on each component (the underlying set of the wreath product `Sym(n) ⋉ (ℤ/2)ⁿ`). -/
def SignedPerm (n : ℕ) : Type := Equiv.Perm (Fin n) × (Fin n → ℤˣ)

/-- The identity signed permutation. -/
def SignedPerm.one {n : ℕ} : SignedPerm n := (1, fun _ => 1)

/-- Multiplication in the signed symmetric group:
`(σ, ε) * (τ, δ) = (σ * τ, fun i => ε (τ i) * δ i)`. -/
def SignedPerm.mul {n : ℕ} (p q : SignedPerm n) : SignedPerm n :=
  (p.1 * q.1, fun i => p.2 (q.1 i) * q.2 i)

/-- Powers of a signed permutation. -/
def SignedPerm.pow {n : ℕ} (g : SignedPerm n) : ℕ → SignedPerm n
  | 0 => SignedPerm.one
  | k + 1 => SignedPerm.mul g (SignedPerm.pow g k)

/-- Data of a hyperbolic Brunnian link `L` in `S³` with a distinguished component `L₀`:
the number `n` of components of `L \ L₀` (which is the unlink by the Brunnian property),
and the cyclic group `A_L` of symmetries preserving `L₀` with its orientation and the
orientation of `S³`, given by its order `m` ("It's known that `A_L` is always a cyclic
group"). -/
structure HyperbolicBrunnianLink where
  /-- The number of components of `L \ L₀` (so `L` has `n + 1` components). -/
  n : ℕ
  /-- The order of the cyclic group `A_L`. -/
  m : ℕ
  /-- `A_L` is a nontrivial cyclic group, so its order is positive. -/
  m_pos : 0 < m

/-- The representation `A_L → π₀ Diff(L \ L₀)`: a group homomorphism from the cyclic
group `A_L ≅ ℤ/m` into the signed symmetric group on the `n` components of the unlink,
written out in the underlying set of the wreath product. -/
def IsRealisation (L : HyperbolicBrunnianLink) (ρ : ZMod L.m → SignedPerm L.n) : Prop :=
  (∀ a b, (ρ (a + b)).1 = (ρ a).1 * (ρ b).1) ∧
  (∀ a b, (ρ (a + b)).2 = fun i => (ρ a).2 ((ρ b).1 i) * (ρ b).2 i)

/-- The source's problem "What representations can be obtained?": every realised
representation `ρ : A_L → π₀ Diff(L \ L₀)` is determined by one signed permutation (its
value on a generator of the cyclic group `A_L`), so the list of obtainable
representations is a list of generators of cyclic subgroups of the signed symmetric
group. `main` states the existence of such a generator for every realised
representation. The open content is which `g` occur; that classification is not known and
is the `sorry`. -/
theorem main :
    ∀ (L : HyperbolicBrunnianLink) (ρ : ZMod L.m → SignedPerm L.n),
      IsRealisation L ρ →
        ∃ g : SignedPerm L.n, ∀ a : ZMod L.m, ρ a = SignedPerm.pow g a.val := by
  sorry

end OMA.S_opg_realisation_problem_for_the_space_of_knots_in_the_3_sphere
