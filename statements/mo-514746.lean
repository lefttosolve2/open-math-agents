import Mathlib

/-!
# Simple Lie algebras from 2-step nilpotent Lie algebras

Source: https://mathoverflow.net/questions/514746
(posed by Daniel Sebald; question text by its MathOverflow author, CC BY-SA)

The source question, verbatim:
"For every finite-dimensional simple complex Lie algebra `g`, is there some 2-step nilpotent
complex Lie algebra `h` such that `g` is isomorphic to a Levi subalgebra of `Der_ℂ(h)`?"

Which part is stated. The open question is stated exactly as posed: for every
finite-dimensional simple complex Lie algebra `g` there is a (finite-dimensional, see below)
2-step nilpotent complex Lie algebra `h` such that `g` is isomorphic to a Levi subalgebra of
the Lie algebra `Der_ℂ(h)` of `ℂ`-derivations of `h`. A proof answers the question yes; a
counterexample `g` refutes it.

Conventions and readings.
- Lie algebras are over `ℂ`; `g` is `Type`-valued, finite-dimensional, and simple in the
  Mathlib sense `LieAlgebra.IsSimple` (no ideals besides `0` and `g`, and `g` is non-abelian).
- "2-step nilpotent" means nilpotency class exactly 2: the lower central series satisfies
  `[h,[h,h]] = 0` and `[h,h] ≠ 0` (so `h` is not abelian). This is the usual meaning of
  "s-step nilpotent" (class `s`). The lower central series is Mathlib's `LieModule.lowerCentralSeries`
  with `LieModule.lowerCentralSeries ℂ h h 1 = [h,h]` and `LieModule.lowerCentralSeries ℂ h h 2 = [h,[h,h]]`.
- `h` is finite-dimensional. The source does not repeat the word for `h`, but this is the
  standard reading: Levi subalgebras and the Levi decomposition `L = S ⊕ rad(L)` are notions
  for finite-dimensional Lie algebras (Levi–Malcev), which `Der_ℂ(h)` is when `h` is,
  and the example the asker gives in the comments (`sp(n, ℂ)` from the Lie algebra of the
  Heisenberg group `H_{n+1}(ℂ)`) is finite-dimensional. Allowing infinite-dimensional `h`
  would weaken the existential claim.
- `Der_ℂ(h)` is Mathlib's `LieDerivation ℂ h h`, the `ℂ`-linear maps `D : h → h` with
  `D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆`, with the commutator Lie bracket.
- A Levi subalgebra of a finite-dimensional Lie algebra `L` over `ℂ` is a
  semisimple subalgebra `S` such that `L = S ⊕ rad(L)` as vector spaces, where `rad(L)` is the
  solvable radical (Mathlib's `LieAlgebra.radical`). This is the standard definition (Levi
  decomposition: `S` is a Levi factor). Here "`S` is a Levi subalgebra" means
  `LieAlgebra.IsSemisimple ℂ S` together with `IsCompl S rad(L)` as `ℂ`-submodules.
- "`g` is isomorphic to a Levi subalgebra" means there is a Levi subalgebra `S` of `Der_ℂ(h)`
  with a Lie algebra isomorphism `S ≃ₗ⁅ℂ⁆ g`.
-/

namespace OMA.S_mo_514746

/-- A Lie algebra `h` over `ℂ` is 2-step nilpotent (nilpotency class exactly 2): its second
lower central term `[h,[h,h]]` vanishes, while its first `[h,h]` does not. -/
def IsTwoStepNilpotent (h : Type) [LieRing h] [LieAlgebra ℂ h] : Prop :=
  LieModule.lowerCentralSeries ℂ h h 2 = ⊥ ∧ LieModule.lowerCentralSeries ℂ h h 1 ≠ ⊥

/-- A Levi subalgebra of a Lie algebra `L` over `ℂ`: a semisimple Lie subalgebra `S` whose
underlying subspace is complementary to the solvable radical of `L`, i.e. `L = S ⊕ rad(L)`. -/
def IsLeviSubalgebra {L : Type} [LieRing L] [LieAlgebra ℂ L] (S : LieSubalgebra ℂ L) : Prop :=
  LieAlgebra.IsSemisimple ℂ S ∧ IsCompl S.toSubmodule (LieAlgebra.radical ℂ L).toSubmodule

/-- For every finite-dimensional simple complex Lie algebra `g` there exist a
finite-dimensional 2-step nilpotent complex Lie algebra `h` and a Levi subalgebra `S` of
`Der_ℂ(h)` with `S ≃ₗ⁅ℂ⁆ g`. -/
theorem main :
    ∀ (g : Type) [LieRing g] [LieAlgebra ℂ g], FiniteDimensional ℂ g →
      LieAlgebra.IsSimple ℂ g →
      ∃ (h : Type) (_ : LieRing h) (_ : LieAlgebra ℂ h),
        FiniteDimensional ℂ h ∧ IsTwoStepNilpotent h ∧
        ∃ S : LieSubalgebra ℂ (LieDerivation ℂ h h),
          IsLeviSubalgebra S ∧ Nonempty (S ≃ₗ⁅ℂ⁆ g) := by
  sorry

end OMA.S_mo_514746
