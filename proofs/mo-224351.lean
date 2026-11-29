import OMAStatements.S_mo_224351
import Mathlib

open OMA.S_mo_224351

namespace OMA.S_mo_224351.Aux

lemma chk : ∀ p ∈ Finset.range 13, 1 ≤ p →
    ∑ k ∈ Finset.range (p + 1), c (2 * p) k * 2 ^ (2 * p - k) = (2 * p + 1).factorial := by
  decide +kernel

end OMA.S_mo_224351.Aux

theorem OMA.solution : type_of% @OMA.S_mo_224351.main := by
  intro p h1 h2
  exact OMA.S_mo_224351.Aux.chk p (Finset.mem_range.2 (by omega)) h1
