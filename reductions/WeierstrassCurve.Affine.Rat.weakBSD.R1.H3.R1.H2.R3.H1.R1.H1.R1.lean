import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H1.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H1.R1.H1
-- Credit: @LiJiaHua1024

/-! Split residual modularity modulo 3 (existence of a normalized weight-2 cusp form
matching `E.LFunction p` at good primes modulo a prime ideal above 3) for elliptic curves
`E / ℚ` with irreducible mod-3 Galois representation into three arithmetic regimes by
integrality of the `j`-invariant (`E.«j».den = 1`) and rational 2-torsion:

* `H1`: integral `j`-invariant (`E.«j».den = 1`, i.e., potentially good reduction everywhere);
* `H2`: non-integral `j`-invariant (`E.«j».den ≠ 1`, multiplicative reduction at some prime)
  with a nontrivial rational 2-torsion point (`∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0`);
* `H3`: non-integral `j`-invariant (`E.«j».den ≠ 1`) with trivial rational 2-torsion. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R1_H1_R1

/-- Residual mod-3 modularity for curves with integral `j`-invariant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    E.«j».den = 1 →
    ∃ N : ℕ, 0 < N ∧
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
    ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ (3 : integralClosure ℤ ℂ) ∈ P ∧
    ∃ M : ℕ, 0 < M ∧ ∃ a : ℕ → integralClosure ℤ ℂ,
      (∀ n : ℕ, 0 < n → n.Coprime M →
        (a n : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
      a 1 = 1 ∧
      (∀ u v : ℕ, 0 < u → 0 < v → u.Coprime v → u.Coprime M → v.Coprime M →
        a (u * v) = a u * a v) ∧
      (∀ p : ℕ, p.Prime → p.Coprime M → ∀ k : ℕ,
        a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - p * a (p ^ k)) ∧
      ∀ p : ℕ, p.Prime → p.Coprime M → a p - (E.LFunction p : integralClosure ℤ ℂ) ∈ P

/-- Residual mod-3 modularity for curves with non-integral `j`-invariant and rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    E.«j».den ≠ 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ N : ℕ, 0 < N ∧
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
    ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ (3 : integralClosure ℤ ℂ) ∈ P ∧
    ∃ M : ℕ, 0 < M ∧ ∃ a : ℕ → integralClosure ℤ ℂ,
      (∀ n : ℕ, 0 < n → n.Coprime M →
        (a n : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
      a 1 = 1 ∧
      (∀ u v : ℕ, 0 < u → 0 < v → u.Coprime v → u.Coprime M → v.Coprime M →
        a (u * v) = a u * a v) ∧
      (∀ p : ℕ, p.Prime → p.Coprime M → ∀ k : ℕ,
        a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - p * a (p ^ k)) ∧
      ∀ p : ℕ, p.Prime → p.Coprime M → a p - (E.LFunction p : integralClosure ℤ ℂ) ∈ P

/-- Residual mod-3 modularity for curves with non-integral `j`-invariant and no rational 2-torsion. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    E.«j».den ≠ 1 →
    ¬ (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ N : ℕ, 0 < N ∧
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
    ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ (3 : integralClosure ℤ ℂ) ∈ P ∧
    ∃ M : ℕ, 0 < M ∧ ∃ a : ℕ → integralClosure ℤ ℂ,
      (∀ n : ℕ, 0 < n → n.Coprime M →
        (a n : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
      a 1 = 1 ∧
      (∀ u v : ℕ, 0 < u → 0 < v → u.Coprime v → u.Coprime M → v.Coprime M →
        a (u * v) = a u * a v) ∧
      (∀ p : ℕ, p.Prime → p.Coprime M → ∀ k : ℕ,
        a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - p * a (p ^ k)) ∧
      ∀ p : ℕ, p.Prime → p.Coprime M → a p - (E.LFunction p : integralClosure ℤ ℂ) ∈ P

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R1.H1 := by
  intro h1 h2 h3 E _ hirr
  classical
  by_cases hj : E.«j».den = 1
  · exact h1 E hirr hj
  · by_cases h2tor : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h2 E hirr hj h2tor
    · exact h3 E hirr hj h2tor

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R1_H1_R1
