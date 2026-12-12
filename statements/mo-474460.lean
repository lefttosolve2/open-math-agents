import Mathlib

/-!
# Adding a rational root can create a nonseparating node

Source: https://mathoverflow.net/questions/474460 (Maleeha)
Credit: @asternberg

For each prime r≥5 take f=X^r−X+r. For every integral α the initial
reduction is squarefree and the new one has exactly one double root α.
Removing its square gives the separable positive-degree branch polynomial
of the normalization. These are the good-reduction and one-node criteria
in odd residue characteristic, giving conductor exponents zero and one.
An ordinary double point contributes even if the two branches split only
over a residue extension. A general factorization criterion is included.
-/

namespace OMA.S_mo_474460

open Polynomial

noncomputable def family (r : ℕ) : ℤ[X] := X^r - X + C (r:ℤ)

theorem main :
    (∀ (k : Type) [Field k] (f : k[X]) (a : k), f.Separable →
      (((f * (X-C a)).Separable ↔ ¬ f.IsRoot a) ∧
       (f.IsRoot a → ∃ q : k[X], f * (X-C a) = (X-C a)^2 * q ∧
         q.Separable ∧ ¬ q.IsRoot a ∧ q.natDegree + 1 = f.natDegree))) ∧
    ∀ (r : ℕ) [Fact (Nat.Prime r)], 5 ≤ r →
      (family r).natDegree = r ∧ (∀ x : ℚ, x^r - x + (r:ℚ) ≠ 0) ∧
      let f := (family r).map (Int.castRingHom (ZMod r))
      f.Separable ∧ f.natDegree = r ∧
      ∀ a : ZMod r, ¬ (f*(X-C a)).Separable ∧
        ∃ q : (ZMod r)[X], f*(X-C a)=(X-C a)^2*q ∧
          q.Separable ∧ q.eval a = -1 ∧ q.natDegree=r-1 := by
  sorry

end OMA.S_mo_474460
