import OMAStatements.S_mo_446643

open AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_446643.main := by
  intro R _ _ _ ι X f _
  constructor
  · intro h
    exact h (IsLocalRing.closedPoint R)
  · rintro ⟨i, x, hx⟩ y
    have hopen : IsOpen (Set.range (f i)) := (f i).isOpenMap.isOpen_range
    have hspec : y ⤳ IsLocalRing.closedPoint R := by
      rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton]
      exact IsLocalRing.le_maximalIdeal y.isPrime.ne_top
    have hy : y ∈ Set.range (f i) := hspec.mem_open hopen ⟨x, hx⟩
    obtain ⟨x', hx'⟩ := hy
    exact ⟨i, x', hx'⟩
