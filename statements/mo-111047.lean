import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Eilenberg–Mac Lane spaces for surface group extensions

Source: https://mathoverflow.net/questions/111047
Credit: @shayan621993
-/

namespace OMA.S_mo_111047

/-- The standard presentation of the fundamental group of the closed orientable surface
of genus `genus`, with the ordered product of commutators as its single relator. -/
abbrev SurfaceGroup (genus : ℕ) :=
  PresentedGroup ({(List.ofFn fun i : Fin genus =>
    let a := FreeGroup.of (i, false)
    let b := FreeGroup.of (i, true)
    a * b * a⁻¹ * b⁻¹).prod} : Set (FreeGroup (Fin genus × Bool)))

/-- The subgroup of inner automorphisms. -/
def innerAutomorphisms (P : Type*) [Group P] : Subgroup (MulAut P) :=
  (MulAut.conj : P →* MulAut P).range

instance (P : Type*) [Group P] : (innerAutomorphisms P).Normal where
  conj_mem f hf a := by
    obtain ⟨p, rfl⟩ := hf
    refine ⟨a p, ?_⟩
    ext x
    change a p * x * (a p)⁻¹ = a (p * a.symm x * p⁻¹)
    simp

/-- The outer automorphism group. -/
abbrev OuterAutomorphisms (P : Type*) [Group P] :=
  MulAut P ⧸ innerAutomorphisms P

/-- The subgroup Γ_G of automorphisms lying over G. -/
abbrev Extension {P : Type*} [Group P] (G : Subgroup (OuterAutomorphisms P)) :
    Subgroup (MulAut P) :=
  G.comap (QuotientGroup.mk' (innerAutomorphisms P))

/-- Existence of a finite CW model for K(P,1). -/
def HasFiniteClassifyingSpace (P : Type*) [Group P] : Prop :=
  ∃ (X : Type) (topology : TopologicalSpace X),
    letI := topology
    ∃ cells : Topology.CWComplex (Set.univ : Set X),
      letI := cells
      Topology.CWComplex.Finite (Set.univ : Set X) ∧ T2Space X ∧ PathConnectedSpace X ∧
        ∃ x : X, Nonempty (FundamentalGroup X x ≃* P) ∧
          ∀ n : ℕ, 2 ≤ n → Subsingleton (HomotopyGroup.Pi n X x)

/-- Injectivity of conjugation records the identification of π with Inn(π) in the
source's displayed extension. In genus one this identification is unavailable. -/
theorem main :
    ∀ (genus : ℕ) (G : Subgroup (OuterAutomorphisms (SurfaceGroup genus))),
      Function.Injective (MulAut.conj : SurfaceGroup genus →* MulAut (SurfaceGroup genus)) →
      IsMulTorsionFree G → HasFiniteClassifyingSpace (Extension G) →
      HasFiniteClassifyingSpace G := by
  sorry

end OMA.S_mo_111047
