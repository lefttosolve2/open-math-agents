import Mathlib

/-!
# OEIS A387385

A387383 selects the compositions whose tuple of offsets, starting at zero
and continuing with the partial sums of the parts, is admissible. A387385
records the least starting prime giving primes at every offset, or zero
if there is none. The entry's conditional existence claim is independent
of the order used to enumerate the compositions, so we quantify over them
directly, including the empty composition.

Sources: https://oeis.org/A387385 and https://oeis.org/A387383.
-/

namespace OMA.S_oeis_a387385

def offsets (parts : List ℕ) : Finset ℕ :=
  (parts.scanl (· + ·) 0).toFinset

def admissible (H : Finset ℕ) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ∃ r : Fin ℓ, ∀ h ∈ H, h % ℓ ≠ r.val

/-- Qualitative prime k-tuple conjecture for translated finite patterns. -/
def primeTupleConjecture : Prop :=
  ∀ H : Finset ℕ, admissible H → {t : ℕ | ∀ h ∈ H, (t + h).Prime}.Infinite

def starts (parts : List ℕ) : Set ℕ :=
  {p | p.Prime ∧ ∀ h ∈ offsets parts, (p + h).Prime}

noncomputable def entry (parts : List ℕ) : ℕ := sInf (starts parts)

theorem main : primeTupleConjecture → ∀ parts : List ℕ,
    (∀ x ∈ parts, 0 < x) → admissible (offsets parts) →
    IsLeast (starts parts) (entry parts) ∧ (entry parts).Prime := by
  sorry

end OMA.S_oeis_a387385
