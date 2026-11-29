import OMAReductions.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1
import Mathlib.Combinatorics.Compactness
-- Credit: @LordMike

/-!
De Bruijn–Erdős for 5 colours. Choose a 5-colouring of each finite induced subgraph and stitch
them with the Rado selection lemma: the global colouring agrees on each finite set `s` with the
colouring of some finite `t ⊇ s`. For an edge `u v`, take `s = {u, v}`; the colouring of
`G.induce t` separates `u` and `v`.
-/

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1.H1 := by
  intro V G h
  classical
  let g : (s : Finset V) → (a : s) → Fin 5 := fun s => (h s).some
  obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype (β := fun _ : V => Fin 5) g
  refine ⟨SimpleGraph.Coloring.mk χ ?_⟩
  intro u v huv
  obtain ⟨t, hst, ht⟩ := hχ {u, v}
  have hu := ht ⟨u, by simp⟩
  have hv := ht ⟨v, by simp⟩
  simp only at hu hv
  rw [hu, hv]
  apply (h t).some.valid
  simpa using huv
