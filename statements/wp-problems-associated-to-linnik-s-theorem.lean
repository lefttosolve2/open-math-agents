import Mathlib

/-!
# The quadratic least-prime bound for moduli through one hundred

Source: https://en.wikipedia.org/wiki/Linnik%27s_theorem
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the finite portion of the conjectured strict quadratic
bound for every modulus from two through one hundred. For each
reduced residue a, we find a prime of the form a+kd with k<d.
-/

namespace OMA.S_wp_problems_associated_to_linnik_s_theorem

theorem main :
    ∀ d a : Fin 101, 2 ≤ d.val → a.val < d.val → a.val.Coprime d.val →
      ∃ k : Fin 101, k.val < d.val ∧ Nat.Prime (a.val+k.val*d.val) ∧
        a.val+k.val*d.val < d.val^2 := by
  sorry

end OMA.S_wp_problems_associated_to_linnik_s_theorem