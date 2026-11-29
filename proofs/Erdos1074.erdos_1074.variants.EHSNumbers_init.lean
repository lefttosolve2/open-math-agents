import FormalConjectures.ErdosProblems.«1074»

-- SPDX-License-Identifier: Apache-2.0
-- The final set equality uses the finite-prefix approach of the upstream Pillai proof.

open Nat Erdos1074

namespace OMA.EHSPrefix

def fromFactors (m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ p ∈ (m ! + 1).primeFactorsList, ¬p ≡ 1 [MOD m]

instance (m : ℕ) : Decidable (fromFactors m) := by
  unfold fromFactors
  infer_instance

def values : Fin 7 → ℕ := ![8, 9, 13, 14, 15, 16, 17]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
lemma prefix : ∀ i : Fin 7, fromFactors (values i) ∧ count fromFactors (values i) = i := by
  decide +kernel

end OMA.EHSPrefix

open OMA.EHSPrefix in
theorem OMA.solution : type_of% @Erdos1074.erdos_1074.variants.EHSNumbers_init := by
  have membership : EHSNumbers = {m | fromFactors m} := by
    ext m
    change (1 ≤ m ∧ ∃ p, p.Prime ∧ ¬p ≡ 1 [MOD m] ∧ p ∣ m ! + 1) ↔ fromFactors m
    simp only [fromFactors, mem_primeFactorsList (Nat.succ_ne_zero (m !))]
    constructor
    · rintro ⟨hm, p, hp, hmod, hd⟩
      exact ⟨hm, p, ⟨hp, hd⟩, hmod⟩
    · rintro ⟨hm, p, ⟨hp, hd⟩, hmod⟩
      exact ⟨hm, p, hp, hmod, hd⟩
  have position (i : Fin 7) : nth fromFactors i = values i := by
    rw [← (prefix i).2]
    exact nth_count (prefix i).1
  rw [membership, show Set.Icc (0 : ℕ) 6 = {0, 1, 2, 3, 4, 5, 6} by ext; simp; omega]
  simp only [Set.image_insert_eq, Set.image_singleton]
  exact congrArg (fun f : Fin 7 → ℕ => ({f 0, f 1, f 2, f 3, f 4, f 5, f 6} : Set ℕ))
    (funext position)
