import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich

/-!
# A cocycle lifting reduction for conductor-32 Sha[3]

Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA.
ORCID 0009-0008-8073-5416. Lean drafting assisted by OpenAI Codex.

The proof lifts a cohomology class to a cocycle and subtracts a boundary so
that its representative is killed by three. Its inputs are the quotient
surjectivity, divisibility of boundaries, and the local Selmer calculation
for these bounded-coefficient representatives. The Kummer argument follows
the general range computation documented by @jangsa in the Left to Solve
strong BSD agent brief.
-/

namespace Level32ShaCocycles

/-- The conductor-32 curve with equation `y² = x³ - x`. -/
def curve : WeierstrassCurve.Affine ℚ :=
  ⟨0, 0, 0, -1, 0⟩

noncomputable abbrev Cocycles :=
  ContinuousCohomology.cocycles curve.galoisRepresentation 1

noncomputable abbrev Cohomology :=
  continuousCohomology 1 curve.galoisRepresentation

/-- The actual quotient map from Mathlib's homogeneous cocycles to cohomology. -/
noncomputable def classOf : Cocycles →+ Cohomology :=
  (ContinuousCohomology.π curve.galoisRepresentation 1).hom.toAddMonoidHom

/-- Every cohomology class has a cocycle representative. -/
def ClassRepresentatives : Prop :=
  Function.Surjective classOf

/-- Each boundary is three times another boundary. -/
def BoundariesThreeDivisible : Prop :=
  ∀ z : Cocycles, classOf z = 0 →
    ∃ b : Cocycles, classOf b = 0 ∧ (3 : ℕ) • b = z

/-- The Selmer calculation on locally trivial cocycles killed by three. -/
def SelmerClassesVanish : Prop :=
  ∀ z : Cocycles, (3 : ℕ) • z = 0 →
    classOf z ∈ curve.tateShafarevich → classOf z = 0

/-- The requested vanishing statement for the subgroup of Sha killed by three. -/
def ShaThreeTrivial : Prop :=
  ∀ x : curve.tateShafarevich, (3 : ℕ) • x = 0 → x = 0

/-- If boundaries divide by three, a class killed by three lifts to a cocycle killed by three. -/
theorem exists_three_torsion_representative
    (hLift : ClassRepresentatives) (hBoundary : BoundariesThreeDivisible)
    (x : Cohomology) (hx : (3 : ℕ) • x = 0) :
    ∃ z : Cocycles, (3 : ℕ) • z = 0 ∧ classOf z = x := by
  obtain ⟨z, hz⟩ := hLift x
  have hThreeBoundary : classOf ((3 : ℕ) • z) = 0 := by
    rw [map_nsmul, hz, hx]
  obtain ⟨b, hb, hThreeB⟩ := hBoundary _ hThreeBoundary
  refine ⟨z - b, ?_, ?_⟩
  · change (nsmulAddMonoidHom (α := Cocycles) 3) (z - b) = 0
    rw [map_sub]
    change (3 : ℕ) • z - (3 : ℕ) • b = 0
    rw [hThreeB, sub_self]
  · rw [map_sub, hz, hb, sub_zero]

/-- Conditional fixed-curve reduction to the bounded-coefficient local Selmer calculation. -/
theorem shaThree_of_cocycle_descent
    (hLift : ClassRepresentatives) (hBoundary : BoundariesThreeDivisible)
    (hSelmer : SelmerClassesVanish) : ShaThreeTrivial := by
  intro x hx
  have hKillClass : (3 : ℕ) • (x : Cohomology) = 0 := by
    have h := congrArg curve.tateShafarevich.subtype hx
    simpa only [map_nsmul, map_zero] using h
  obtain ⟨z, hThreeZ, hz⟩ :=
    exists_three_torsion_representative hLift hBoundary (x : Cohomology) hKillClass
  have hLocal : classOf z ∈ curve.tateShafarevich := by
    rw [hz]
    exact x.property
  apply Subtype.ext
  change (x : Cohomology) = 0
  exact hz.symm.trans (hSelmer z hThreeZ hLocal)

#print axioms exists_three_torsion_representative
#print axioms shaThree_of_cocycle_descent

end Level32ShaCocycles
