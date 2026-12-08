import Mathlib

/-!
# A Z-basis of a module given by a pseudobasis over a number field
Source: https://mathoverflow.net/questions/428174
The asker has a module M = v_1 a_1 + ... + v_n a_n inside K^m, given by a pseudobasis (v_i, a_i),
with v_i in K^m and a_i fractional ideals of the ring of integers of a number field K of degree d, and
asks how to obtain a Z-basis of M. Claim: if v_1..v_n are K-linearly independent and
(a_i1, ..., a_id) is a Z-basis of the fractional ideal a_i (as is always available), then the
n*d vectors a_ij * v_i form a Z-basis of M: they are Z-linearly independent and Z-span exactly
M = { sum_i x_i v_i : x_i in a_i }.
-/

namespace OMA.S_mo_428174

open scoped NumberField

theorem main : ∀ (K : Type) [Field K] [NumberField K] (m n : ℕ)
    (I : Fin n → FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    (v : Fin n → (Fin m → K)), LinearIndependent K v →
    ∀ (a : Fin n → Fin (Module.finrank ℚ K) → K),
    (∀ i, LinearIndependent ℤ (a i) ∧
      (Submodule.span ℤ (Set.range (a i)) : Set K) = ((I i : Submodule (𝓞 K) K) : Set K)) →
    LinearIndependent ℤ (fun p : Fin n × Fin (Module.finrank ℚ K) => a p.1 p.2 • v p.1) ∧
    (Submodule.span ℤ (Set.range
        (fun p : Fin n × Fin (Module.finrank ℚ K) => a p.1 p.2 • v p.1)) : Set (Fin m → K)) =
      {w | ∃ x : Fin n → K, (∀ i, x i ∈ I i) ∧ w = ∑ i, x i • v i} := by
  sorry

end OMA.S_mo_428174
