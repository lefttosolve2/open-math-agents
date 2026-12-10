import Mathlib

/-!
# Behaviour of densities of places of finitely generated fields under specialisation

Source: https://mathoverflow.net/questions/250465 (user98708, CC BY-SA 3.0).

The question starts with a morphism of irreducible finite type schemes over
`Spec ℤ`, with positive-dimensional base `Y`. For each closed point of the
fiber over the generic point of `Y`, restrict the given set `S` of closed
points of `X` to the closure of that point in `X`. The author asks:

> Does this imply that $S$ has density $0$ (or $1$) in $X$?

Here the antecedent is that each restriction has the indicated density in
its own closure. The source uses asymptotic counting by residue field size
when the scheme dominates `Spec ℤ` and the right-hand zeta ratio limit at
its dimension otherwise. A closed point of a closed subscheme is closed
in the ambient scheme and has the same residue field there. Thus the density
on a closure can use its subspace topology and closed points of `X`.

`Transfers r` is the proposed implication for density `r`. The conclusion
answers both choices of density in the question.
-/

open AlgebraicGeometry CategoryTheory Filter Set Topology

namespace OMA.S_mo_250465

noncomputable section

abbrev Z := Spec (CommRingCat.of ℤ)

noncomputable def norm {X : Scheme.{0}} (x : X) : ℕ :=
  Nat.card (X.residueField x)

def boundedClosed {X : Scheme.{0}} (C : Set X) (n : ℕ) : Set X :=
  {x ∈ C | IsClosed ({x} : Set X) ∧ norm x ≤ n}

noncomputable def series {X : Scheme.{0}} (C : Set X) (s : ℝ) : ℝ :=
  ∑' x : {x : X // x ∈ C ∧ IsClosed ({x} : Set X)}, (norm x.1 : ℝ) ^ (-s)

noncomputable def dimension {X : Scheme.{0}} (C : Set X) : ℝ :=
  ((topologicalKrullDim C).unbotD 0).toNat

noncomputable def HasDensity {X : Scheme.{0}} (π : X ⟶ Z) (C S : Set X) (r : ℝ) : Prop := by
  classical
  exact if Dense (π '' C) then
      Tendsto (fun n : ℕ ↦ ((boundedClosed (C ∩ S) n).ncard : ℝ) /
        (boundedClosed C n).ncard) atTop (𝓝 r)
    else
      Tendsto (fun s : ℝ ↦ series (C ∩ S) s / series C s) (𝓝[>] (dimension C)) (𝓝 r)

def Transfers (r : ℝ) : Prop :=
  ∀ (X Y : Scheme.{0}) (πX : X ⟶ Z) (πY : Y ⟶ Z) (f : X ⟶ Y),
    f ≫ πY = πX → LocallyOfFiniteType πX → QuasiCompact πX →
    LocallyOfFiniteType πY → QuasiCompact πY →
    IrreducibleSpace X → IrreducibleSpace Y →
    0 < topologicalKrullDim X → 0 < topologicalKrullDim Y →
    ∀ (η : Y) (_ : IsGenericPoint η (univ : Set Y)) (S : Set X),
      S ⊆ {x | IsClosed ({x} : Set X)} →
      (∀ x : f.fiber η, IsClosed {x} →
        HasDensity πX (closure {f.fiberι η x}) S r) →
      HasDensity πX univ S r

theorem main : ¬ Transfers 0 ∧ ¬ Transfers 1 := by
  sorry

end

end OMA.S_mo_250465
