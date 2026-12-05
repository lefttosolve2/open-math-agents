import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1

-- Reduction SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H4.R2 of step SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H4
-- Credit: @para1lel

open IsLocalRing TensorProduct RingTheory.Sequence

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R2

/-- At full combined depth the ordinary tensor length computes the intersection multiplicity. -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] (P Q : Ideal S) (xs ys : List S),
    IsWeaklyRegular (S ⧸ P) xs → IsWeaklyRegular (S ⧸ Q) ys →
    (∀ x ∈ xs, x ∈ maximalIdeal S) → (∀ y ∈ ys, y ∈ maximalIdeal S) →
    (maximalIdeal S).spanFinrank ≤ xs.length + ys.length →
    IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) =
      (Module.length S ((S ⧸ P) ⊗[S] (S ⧸ Q))).toNat

/-- Complementary prime quotients for which every pair of regular sequences is too short. -/
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime], P ≠ ⊥ → Q ≠ ⊥ →
    IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S →
    (∀ xs ys : List S, IsWeaklyRegular (S ⧸ P) xs → IsWeaklyRegular (S ⧸ Q) ys →
      (∀ x ∈ xs, x ∈ maximalIdeal S) → (∀ y ∈ ys, y ∈ maximalIdeal S) →
      xs.length + ys.length < (maximalIdeal S).spanFinrank) →
    0 ≤ Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q)

theorem main : H1 → H2 → OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1.H4 := by
  intro h₁ h₂ S _ _ _ P Q _ _ hp hq hf hd
  by_contra hn
  apply hn
  apply h₂ S P Q hp hq hf hd
  intro xs ys hx hy hmx hmy
  by_contra! h
  exact hn ((h₁ S P Q xs ys hx hy hmx hmy h hf).symm ▸ Int.natCast_nonneg _ )

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R2
