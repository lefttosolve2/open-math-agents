import FormalConjectures.ErdosProblems.«878»

/-! The coprime witness has sum 400, which exceeds the running maximum of f at 210. -/
open Erdos878 Finset in
theorem OMA.solution : type_of% @Erdos878.erdos_878.parts.iii_all := by
  intro h
  apply (show ¬ 400 ≤ maxUpTo f 210 by decide +kernel)
  rw [h 210]
  refine le_trans ?_ (le_sup (b := 210) (by decide))
  classical
  unfold F
  refine le_sup (f := fun s : Finset ℕ => ∑ a ∈ s, a) (b := {125, 128, 147}) ?_
  rw [mem_filter, mem_powerset]
  exact ⟨by decide, by decide, by decide, fun a ha p hp hd =>
    hp.dvd_of_dvd_pow (hd.trans (by fin_cases ha <;> decide : a ∣ 210 ^ 7))⟩
