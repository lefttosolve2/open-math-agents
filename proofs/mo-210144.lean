import OMAStatements.S_mo_210144
import Mathlib

/-!
# Proof of mo-210144

Evaluates `(Finset.Icc 1 4).lcm id = 12`, notes any `d ∣ 12` satisfies `d ≤ 12` (so
`d ∈ Finset.Icc 1 12`), and closes the set equality by `ext` and finite kernel checking.
-/

open OMA.S_mo_210144

theorem OMA.solution : type_of% @OMA.S_mo_210144.main := by
  have hlcm : (Finset.Icc 1 4).lcm id = 12 := by decide
  rw [hlcm]
  ext q
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, d, hdvd, rfl⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hd_le : d ≤ 12 := Nat.le_of_dvd (by decide) hdvd
    interval_cases d <;>
      first | exact absurd hdvd (by decide) | exact absurd hq (by decide) | decide
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by decide, 1, by decide, rfl⟩
    · exact ⟨by decide, 2, by decide, rfl⟩
    · exact ⟨by decide, 4, by decide, rfl⟩
    · exact ⟨by decide, 6, by decide, rfl⟩
    · exact ⟨by decide, 12, by decide, rfl⟩
