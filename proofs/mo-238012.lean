import OMAStatements.S_mo_238012
import Mathlib

/-!
# Proof of MO 238012: Sums of three distinct matrices in `SL₂(𝔽₂)`

Over `ZMod 2`, restricting `(B, C, D)` to the 6-element subset `sl = {M | M.det = 1}` reduces
the characterization `(∃ B C D ∈ sl, distinct ∧ A = B + C + D) ↔ A.det = 0` to `16 × 6³` checks
by kernel `decide`.
-/

private abbrev M2 := Matrix (Fin 2) (Fin 2) (ZMod 2)

private def sl2 : Finset M2 := Finset.univ.filter (fun B : M2 => B.det = 1)

private lemma sl2_spec : ∀ A : M2,
    (∃ B ∈ sl2, ∃ C ∈ sl2, ∃ D ∈ sl2, B ≠ C ∧ B ≠ D ∧ C ≠ D ∧ A = B + C + D) ↔
      A.det = 0 := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_238012.main := by
  intro A
  rw [← sl2_spec A]
  constructor
  · rintro ⟨B, C, D, hB, hC, hD, hBC, hBD, hCD, hA⟩
    exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩,
      C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩,
      D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩, hBC, hBD, hCD, hA⟩
  · rintro ⟨B, hB, C, hC, D, hD, hBC, hBD, hCD, hA⟩
    exact ⟨B, C, D, (Finset.mem_filter.mp hB).2, (Finset.mem_filter.mp hC).2,
      (Finset.mem_filter.mp hD).2, hBC, hBD, hCD, hA⟩
