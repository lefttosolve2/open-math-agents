import Mathlib

/-!
# Idempotent preradicals detecting the zero module

Source: https://mathoverflow.net/questions/330447
Credit: @czm111111

The question explicitly allows left modules over an associative ring.
We work with any unital ring, without requiring left Noetherianity.

Construction of all members of X. For each proper left ideal I independently
choose a nonzero submodule of R/I. Include these as generators and add any
other modules, with no closure conditions. Take the trace, i.e. sum all
images of all generators. The second assertion compares two presentations.

One can also impose arbitrary simultaneous upper bounds U(M), without
requiring U to be functorial. A cyclic-quotient test decides existence in
the sense of an iff. Whenever a solution exists the trace of the modules
respecting the bounds gives the greatest solution.
-/

namespace OMA.S_mo_330447

universe u
variable {R : Type u} [Ring R]

abbrev Assignment (R : Type u) [Ring R] := (M : ModuleCat.{u} R) → Submodule R M

/-- Naturality of the submodules, idempotence, and detection of zero. -/
def InX (τ : Assignment R) : Prop :=
  (∀ {M N : ModuleCat.{u} R} (f : M →ₗ[R] N), (τ M).map f ≤ τ N) ∧
  (∀ M, τ (ModuleCat.of R (τ M)) = ⊤) ∧
  (∀ M : ModuleCat.{u} R, Nontrivial M → τ M ≠ ⊥)

/-- Left ideals are submodules of the left regular module. -/
abbrev Proper (R : Type u) [Ring R] := {I : Submodule R R // I ≠ ⊤}

abbrev Choices (R : Type u) [Ring R] :=
  (I : Proper R) → {S : Submodule R (R ⧸ I.val) // S ≠ ⊥}

def family (c : Choices R) (extra : Set (ModuleCat.{u} R)) : Set (ModuleCat.{u} R) :=
  Set.range (fun I => ModuleCat.of R (c I).val) ∪ extra

noncomputable def gen (T : Set (ModuleCat.{u} R)) : Assignment R :=
  fun M => ⨆ N ∈ T, ⨆ f : N →ₗ[R] M, LinearMap.range f

def respects (U : Assignment R) : Set (ModuleCat.{u} R) :=
  {N | ∀ (M : ModuleCat.{u} R) (f : N →ₗ[R] M), LinearMap.range f ≤ U M}

def cyclicTest (U : Assignment R) : Prop :=
  ∀ I : Proper R, ∃ S : Submodule R (R ⧸ I.val), S ≠ ⊥ ∧
    ∀ (M : ModuleCat.{u} R) (f : S →ₗ[R] M), LinearMap.range f ≤ U M

theorem main : ∀ (R : Type u) [Ring R],
    (∀ τ : Assignment R, InX τ ↔
      ∃ (c : Choices R) (extra : Set (ModuleCat.{u} R)), τ = gen (family c extra)) ∧
    (∀ T V : Set (ModuleCat.{u} R),
      gen T ≤ gen V ↔ ∀ N ∈ T, gen V N = ⊤) ∧
    (∀ U : Assignment R,
      ((∃ τ : Assignment R, InX τ ∧ τ ≤ U) ↔ cyclicTest U) ∧
      (cyclicTest U → IsGreatest {τ : Assignment R | InX τ ∧ τ ≤ U}
        (gen (respects U)))) := by
  sorry

end OMA.S_mo_330447
