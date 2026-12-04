import OMAReductions.R_oeis_a253809_R1

namespace OMA.R_oeis_a253809_R1

open OMA.S_oeis_a253809 (IsOrderedMarkoff)

theorem fin26_markoff_classification :
    ∀ x y z : Fin 26,
      (0 < x.val ∧ x.val ≤ y.val ∧ y.val ≤ z.val ∧
        x.val ^ 2 + y.val ^ 2 + z.val ^ 2 = 3 * x.val * y.val * z.val) →
      (x.val = 1 ∧ y.val = 1 ∧ z.val = 1) ∨
      (x.val = 1 ∧ y.val = 1 ∧ z.val = 2) ∨
      (x.val = 1 ∧ y.val = 2 ∧ z.val = 5) ∨
      (x.val = 1 ∧ y.val = 5 ∧ z.val = 13) := by
  decide +kernel

theorem bounded_markoff_classification {x y z : ℕ} (hz : z ≤ 25)
    (h : IsOrderedMarkoff x y z) :
    (x = 1 ∧ y = 1 ∧ z = 1) ∨
    (x = 1 ∧ y = 1 ∧ z = 2) ∨
    (x = 1 ∧ y = 2 ∧ z = 5) ∨
    (x = 1 ∧ y = 5 ∧ z = 13) := by
  have hxy : x ≤ y := h.2.1
  have hyz : y ≤ z := h.2.2.1
  exact fin26_markoff_classification ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨z, by omega⟩ h

end OMA.R_oeis_a253809_R1

theorem OMA.solution : OMA.R_oeis_a253809_R1.H1 := by
  intro x y x' y' z hz h h'
  have hc := OMA.R_oeis_a253809_R1.bounded_markoff_classification hz h
  have hc' := OMA.R_oeis_a253809_R1.bounded_markoff_classification hz h'
  rcases hc with hc | hc | hc | hc <;>
    rcases hc' with hc' | hc' | hc' | hc' <;> omega
