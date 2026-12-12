import OMAStatements.S_mo_412023
import Mathlib

/-!
# Proof of mo-412023

Proves that in a commutative group, every positive-index term of the derived series
is trivial, so membership is equivalent to equality with `1`.
-/

open OMA.S_mo_412023

theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  have h1 : derivedSeries G 1 = ⊥ := by
    rw [derivedSeries_succ, derivedSeries_zero, ← le_bot_iff, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_def]
    simp [mul_comm a b]
  have hk_bot : derivedSeries G k = ⊥ := by
    have hle : derivedSeries G k ≤ derivedSeries G 1 :=
      derivedSeries_antitone (G := G) hk
    rw [h1] at hle
    exact le_bot_iff.mp hle
  rw [hk_bot, Subgroup.mem_bot]
