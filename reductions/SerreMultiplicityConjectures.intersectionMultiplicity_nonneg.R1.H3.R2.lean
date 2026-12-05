import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1

/-!
# Serre's intersection multiplicity conjecture: the exact target, split four ways

This reduces the step `SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H3`
-- for prime ideals `P Q` of a complete regular local ring `S` whose tensor of quotients has
finite length: the dimension inequality plus vanishing of the intersection multiplicity below
the diagonal -- into four strictly easier statements.

The first is the dimension inequality itself (Serre's theorem, proved through the
`Ext`/`Tor` vanishing dimension estimate). The other three are the vanishing statement
(Roberts' theorem, via Gillet-Soule's localized Chern character / Adams operations), split by
the characteristic of the residue field, which is how the theorem is actually proved:

* equal characteristic: Adams operations on the coefficient field;
* unramified mixed characteristic: the same after the Cohen presentation over an unramified
  Cohen ring;
* ramified mixed characteristic: transport along the hypersurface presentation given by
  Cohen's structure theorem.

Every case is strictly weaker than the target, and none of them mentions the other half.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R2

open IsLocalRing
open scoped TensorProduct

/-- Serre's dimension inequality for prime quotients of a complete regular local ring. -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) ≤ ringKrullDim S

/-- Vanishing below the diagonal in equal characteristic: the characteristic of the residue field
is zero in `S`. -/
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) = 0 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- Vanishing below the diagonal in unramified mixed characteristic: the characteristic of the
residue field is a nonzero element of `S` outside the square of the maximal ideal. -/
def H3 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∉ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- Vanishing below the diagonal in ramified mixed characteristic: the characteristic of the
residue field is a nonzero element of the square of the maximal ideal. -/
def H4 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1.H3 := by
  intro h1 h2 h3 h4 S _ _ _ P Q _ _ hfin
  refine ⟨h1 S P Q hfin, ?_⟩
  intro hdim
  by_cases h0 : (ringChar (ResidueField S) : S) = 0
  · exact h2 S h0 P Q hfin hdim
  · by_cases hm : (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2
    · exact h4 S ⟨h0, hm⟩ P Q hfin hdim
    · exact h3 S ⟨h0, hm⟩ P Q hfin hdim

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R2
