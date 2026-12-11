import OMAStatements.S_mo_343742
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic

/-!
Frobenius's character formula separates the representation theory from a
question about integer coefficients. The cycle profile below omits fixed
points, which contribute the missing factors of the first power sum.
-/

namespace OMA.R_mo_343742_R1

open OMA.S_mo_343742
open scoped BigOperators

/-- Frobenius's formula for the irreducible characters of the symmetric group.
The coefficient at the identity is the degree of the character. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (ρ : MatRep n d), IrreducibleRep ρ →
    let coeff (p : Fin n → ℕ) (m : Multiset ℕ) : ℤ :=
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun i => p i + (n - 1 - i.val)))
        (((Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2)).prod
            (fun ij => MvPolynomial.X ij.1 - MvPolynomial.X ij.2) : MvPolynomial (Fin n) ℤ) *
         ((m + Multiset.replicate (n - m.sum) 1).map
            (fun k => ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ k)).prod)
    ∃ p : {p : Fin n → ℕ // Antitone p ∧ (∑ i, p i) = n},
      (d : ℂ) = (coeff p.val 0 : ℂ) ∧
      ∀ g : Sym n, character ρ g = (coeff p.val g.cycleType : ℂ)

/-- Each partition row of Frobenius coefficients has a cycle profile at which
its ratio to the identity coefficient differs from all other rows' ratios.
The condition uses cross products of integers. -/
def H2 : Prop :=
  ∀ n : ℕ,
    let Part := {p : Fin n → ℕ // Antitone p ∧ (∑ i, p i) = n}
    let coeff (p : Fin n → ℕ) (m : Multiset ℕ) : ℤ :=
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun i => p i + (n - 1 - i.val)))
        (((Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2)).prod
            (fun ij => MvPolynomial.X ij.1 - MvPolynomial.X ij.2) : MvPolynomial (Fin n) ℤ) *
         ((m + Multiset.replicate (n - m.sum) 1).map
            (fun k => ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ k)).prod)
    ∀ p : Part, ∃ m : Multiset ℕ, m.sum ≤ n ∧ (∀ k ∈ m, 2 ≤ k) ∧
      ∀ q : Part, q ≠ p →
        coeff q.val m * coeff p.val 0 ≠ coeff p.val m * coeff q.val 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_343742.main := by
  intro h1 h2 n d ρ hρ
  obtain ⟨p, hpDegree, hp⟩ := h1 n d ρ hρ
  obtain ⟨m, hsum, hparts, hsep⟩ := h2 n p
  obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)).2
    ⟨by simpa using hsum, hparts⟩
  refine ⟨g, ?_⟩
  intro e σ hσ hdistinct hratio
  obtain ⟨q, hqDegree, hq⟩ := h1 n e σ hσ
  have hqp : q ≠ p := by
    intro heq
    apply hdistinct
    funext x
    rw [hq x, hp x, heq]
  have he0 : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hσ.1)
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hρ.1)
  have hmul := (div_eq_div_iff he0 hd0).mp hratio
  rw [hq g, hp g, hg, hpDegree, hqDegree] at hmul
  exact hsep q hqp (by exact_mod_cast hmul)

end OMA.R_mo_343742_R1
