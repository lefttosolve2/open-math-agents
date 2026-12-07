import OMAStatements.S_mo_396107
import Mathlib

/-!
# Proof of mo-396107

Verifies Delsarte's `q`-binomial identity `Ident q v m s r` for `q ∈ {2, 3, 4}`
and `v ≤ 6` (`s, r ≤ m`, `r + m ≤ v`) by splitting on `q` and certifying each
finite parameter range via `decide +kernel`.
-/

namespace OMA.P_mo_396107

open OMA.S_mo_396107

private lemma check_q2 : ∀ v ∈ Finset.range 7, ∀ m ∈ Finset.range (v + 1),
    ∀ s ∈ Finset.range (m + 1), ∀ r ∈ Finset.range (m + 1), r + m ≤ v → Ident 2 v m s r := by
  decide +kernel

private lemma check_q3 : ∀ v ∈ Finset.range 7, ∀ m ∈ Finset.range (v + 1),
    ∀ s ∈ Finset.range (m + 1), ∀ r ∈ Finset.range (m + 1), r + m ≤ v → Ident 3 v m s r := by
  decide +kernel

private lemma check_q4 : ∀ v ∈ Finset.range 7, ∀ m ∈ Finset.range (v + 1),
    ∀ s ∈ Finset.range (m + 1), ∀ r ∈ Finset.range (m + 1), r + m ≤ v → Ident 4 v m s r := by
  decide +kernel

theorem main_proof : ∀ q ∈ ({2, 3, 4} : Finset ℕ), ∀ v ∈ Finset.range 7, ∀ m ∈ Finset.range (v + 1),
    ∀ s ∈ Finset.range (m + 1), ∀ r ∈ Finset.range (m + 1), r + m ≤ v → Ident q v m s r := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact check_q2
  · exact check_q3
  · exact check_q4

end OMA.P_mo_396107

theorem OMA.solution : type_of% @OMA.S_mo_396107.main := OMA.P_mo_396107.main_proof
