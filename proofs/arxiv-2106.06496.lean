import OMAStatements.S_arxiv_2106_06496
import Mathlib

/-!
Take a chordless cycle through `a`, say `a` is its `i`-th arrow. The endpoints of `b` are those
of `a`, hence vertices of the cycle, so `b` is an arrow of the cycle (no chords), say the `k`-th.
Its source is the `k`-th vertex and also the `i`-th vertex, so `k = i` and `b = a`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_06496.main := by
  intro V A src dst h a b hs hd
  obtain ⟨C, i, rfl⟩ := h a
  have hb : b ∈ Set.range C.arrow := by
    apply C.full
    · rw [← hs, C.source]
      exact Set.mem_range_self _
    · rw [← hd, C.target]
      exact Set.mem_range_self _
  obtain ⟨k, rfl⟩ := hb
  have hv : C.vertex i = C.vertex k := by
    rw [← C.source i, ← C.source k]
    exact hs
  rw [C.vertex.injective hv]
