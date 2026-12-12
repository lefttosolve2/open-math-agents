import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Formal reductions for conductor-32 Sha[3]

Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA.
ORCID 0009-0008-8073-5416. Lean drafting assisted by OpenAI Codex.

The Selmer argument consumes the degree-three Kummer obstruction map and its
range property as explicit inputs. The corresponding range computation for
elliptic curve Selmer groups is described in notes by @jangsa in the
Left to Solve strong BSD agent brief, under “General n-Selmer group size.”
The arithmetic route consumes the 3-part of the Sha order formula as an
explicit hypothesis.
-/

namespace Level32Sha

/-- The conductor-32 curve with equation `y² = x³ - x`. -/
def curve : WeierstrassCurve.Affine ℚ :=
  ⟨0, 0, 0, -1, 0⟩

/-- The vanishing statement for the subgroup of Sha killed by three. -/
def ShaThreeTrivial : Prop :=
  ∀ x : curve.tateShafarevich, (3 : ℕ) • x = 0 → x = 0

/-- A trivial 3-Selmer group implies Sha[3] vanishes, given the Kummer range property. -/
theorem shaThree_of_selmer
    {SelmerThree : Type*} [AddCommGroup SelmerThree]
    (obstruction : SelmerThree →+ curve.tateShafarevich)
    (hKummer : ∀ x : curve.tateShafarevich, (3 : ℕ) • x = 0 →
      ∃ s : SelmerThree, obstruction s = x)
    (hSelmer : Subsingleton SelmerThree) : ShaThreeTrivial := by
  intro x hx
  obtain ⟨s, hs⟩ := hKummer x hx
  have hs0 : s = 0 := @Subsingleton.elim _ hSelmer s 0
  rw [hs0, map_zero] at hs
  exact hs.symm

/-- The 3-part of the order formula gives a second sufficient arithmetic hypothesis. -/
theorem shaThree_of_three_not_dvd_card
    (hOrder : ¬ 3 ∣ Nat.card curve.tateShafarevich) : ShaThreeTrivial := by
  have hCoprime : (Nat.card curve.tateShafarevich).Coprime 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr hOrder).symm
  have hInjective : Function.Injective (fun a : curve.tateShafarevich => (3 : ℕ) • a) :=
    (Nat.Coprime.nsmul_right_bijective hCoprime).injective
  intro x hx
  apply hInjective
  change (3 : ℕ) • x = (3 : ℕ) • (0 : curve.tateShafarevich)
  rw [hx, nsmul_zero]

#print axioms ShaThreeTrivial
#print axioms shaThree_of_selmer
#print axioms shaThree_of_three_not_dvd_card

end Level32Sha
