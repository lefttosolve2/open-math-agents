import OMAReductions.R_oeis_a253809_R1

namespace OMA.P_oeis_a253809_R1_H1

theorem small_triples : ∀ z ∈ Finset.range 26, ∀ y ∈ Finset.range 26, ∀ x ∈ Finset.range 26,
    0 < x → x ≤ y → y ≤ z → x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z →
    (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = 1 ∧ y = 1 ∧ z = 2) ∨
    (x = 1 ∧ y = 2 ∧ z = 5) ∨ (x = 1 ∧ y = 5 ∧ z = 13) := by
  decide +kernel

end OMA.P_oeis_a253809_R1_H1

theorem OMA.solution : OMA.R_oeis_a253809_R1.H1 := by
  intro x y x' y' z hz h h'
  obtain ⟨hx0, hxy, hyz, he⟩ := h
  obtain ⟨hx0', hxy', hyz', he'⟩ := h'
  have k1 := OMA.P_oeis_a253809_R1_H1.small_triples z (Finset.mem_range.mpr (by omega))
    y (Finset.mem_range.mpr (by omega)) x (Finset.mem_range.mpr (by omega))
    hx0 hxy hyz he
  have k2 := OMA.P_oeis_a253809_R1_H1.small_triples z (Finset.mem_range.mpr (by omega))
    y' (Finset.mem_range.mpr (by omega)) x' (Finset.mem_range.mpr (by omega))
    hx0' hxy' hyz' he'
  omega
