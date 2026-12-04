import Mathlib

/-!
# Pollard's inequality: the generalisation of the Cauchy-Davenport theorem

Source: https://mathoverflow.net/questions/198442

The question recalls Pollard's inequality and asks for a proof of it (beyond the known induction
on `|B|`, it asks whether one can induct on `t`). For a prime `p` and sets `A`, `B` of residues
mod `p` with `|B| ≤ |A|`, let `N_i` be the number of residues having at least `i` representations
as `a + b` with `a ∈ A`, `b ∈ B`. We state Pollard's theorem (1974) in his range `1 ≤ t ≤ |B|`:
`N_1 + ... + N_t ≥ min (t (|A| + |B| - t), t p)`. The case `t = 1` is the Cauchy-Davenport theorem.
-/

namespace OMA.S_mo_198442

theorem main : ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (t : ℕ),
    B.card ≤ A.card → 1 ≤ t → t ≤ B.card →
    min (t * (A.card + B.card - t)) (t * p) ≤
      ∑ i ∈ Finset.Icc 1 t,
        (Finset.univ.filter fun x : ZMod p =>
          i ≤ ((A ×ˢ B).filter fun ab : ZMod p × ZMod p => ab.1 + ab.2 = x).card).card := by
  sorry

end OMA.S_mo_198442
