import Mathlib

namespace OMA.S_mo_428174

open scoped nonZeroDivisors NumberField
open Module

theorem main : ∀ (K : Type*) [Field K] [NumberField K] (m n : ℕ)
    (v : Fin n → Fin m → K) (hv : LinearIndependent K v)
    (I : Fin n → FractionalIdeal (𝓞 K)⁰ K)
    (b : ∀ i, Basis (Fin (Module.finrank ℚ K)) ℤ (I i))
    (e : Basis (Fin (Module.finrank ℚ K)) ℚ K),
    let d := Module.finrank ℚ K
    let Z : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ :=
      fun r p => e.repr ((b p.1 p.2 : K) * v p.1 r.1) r.2
    ∀ y : Fin m → K,
      (∃ a : ∀ i, I i, ∑ i, (a i : K) • v i = y) ↔
        ∃! c : Fin n × Fin d → ℤ, ∀ r : Fin m × Fin d,
          (Z.mulVec (fun p => (c p : ℚ))) r = e.repr (y r.1) r.2 := by
  sorry

end OMA.S_mo_428174
