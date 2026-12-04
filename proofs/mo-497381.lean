import OMAStatements.S_mo_497381
import Mathlib

open OMA.S_mo_497381 in
-- Metric axioms for mu x + mu y - 2 mu (x ⊓ y) versus strict monotonicity plus the upper-bound inequality.
theorem OMA.solution : type_of% @OMA.S_mo_497381.main := by
  intro L _ μ hμ0 hmono
  constructor
  · rintro ⟨_, _, hzero, htri⟩
    constructor
    · intro x y hxy
      have hle := hmono hxy.le
      rcases hle.lt_or_eq with h | h
      · exact h
      · exfalso
        have : valuationDist μ x y = 0 := by
          unfold valuationDist
          rw [inf_eq_left.mpr hxy.le]; linarith
        exact hxy.ne ((hzero x y).mp this)
    · intro a b c hac hbc
      have h := htri a c b
      unfold valuationDist at h
      rw [inf_eq_left.mpr hac, inf_eq_right.mpr hbc] at h
      linarith
  · rintro ⟨hstrict, hsub⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      unfold valuationDist
      have h1 := hmono (inf_le_left : x ⊓ y ≤ x)
      have h2 := hmono (inf_le_right : x ⊓ y ≤ y)
      linarith
    · intro x y
      unfold valuationDist
      rw [inf_comm]; ring
    · intro x y
      constructor
      · intro h
        unfold valuationDist at h
        have h1 := hmono (inf_le_left : x ⊓ y ≤ x)
        have h2 := hmono (inf_le_right : x ⊓ y ≤ y)
        have e1 : μ (x ⊓ y) = μ x := by linarith
        have e2 : μ (x ⊓ y) = μ y := by linarith
        have f1 : x ⊓ y = x := by
          rcases (inf_le_left : x ⊓ y ≤ x).lt_or_eq with hl | he
          · exact absurd e1 (hstrict hl).ne
          · exact he
        have f2 : x ⊓ y = y := by
          rcases (inf_le_right : x ⊓ y ≤ y).lt_or_eq with hl | he
          · exact absurd e2 (hstrict hl).ne
          · exact he
        rw [← f1, f2]
      · rintro rfl
        unfold valuationDist
        rw [inf_idem]; ring
    · intro x y z
      unfold valuationDist
      have h := hsub (x ⊓ y) (y ⊓ z) y inf_le_right inf_le_left
      have hle : x ⊓ y ⊓ (y ⊓ z) ≤ x ⊓ z :=
        le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
      have h3 := hmono hle
      linarith
