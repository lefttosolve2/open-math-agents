import OMAStatements.S_mo_269468
import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_269468.main := by
  intro p _ h
  obtain ⟨n, -, hn⟩ := h (Over.mk (𝟙 _))
  obtain ⟨a, -, ha⟩ := hn 0
  apply ha
  have ht : IsTerminal (Over.mk (𝟙 (Spec (CommRingCat.of (LaurentSeries (ZMod p)))))) :=
    Over.mkIdTerminal
  exact ⟨(ht.isTerminalObj (Over.pullback (Spec.map (CommRingCat.ofHom a.toRingHom)))).uniqueUpToIso ht⟩

