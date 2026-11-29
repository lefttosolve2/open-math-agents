import Mathlib

namespace OMA.S_mo_176951

def box (k B : ℕ) : Finset (Matrix (Fin k) (Fin k) ℤ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(B : ℤ)) (B : ℤ)

theorem main : ∀ k B C : ℕ, 0 < k → 0 < B → B < C →
    ∀ b ≤ B, k.factorial * b ^ k ≤ C →
      2 * ((box k B).filter fun A => (C : ℤ) < A.det).card ≤
        (2 * B + 1) ^ (k * k) - (2 * b + 1) ^ (k * k) := by sorry

end OMA.S_mo_176951
