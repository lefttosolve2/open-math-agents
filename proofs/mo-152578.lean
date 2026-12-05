import OMAStatements.S_mo_152578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_152578.main := by
  intro V G n c e hn i j
  constructor
  · rintro ⟨u, v, huv, rfl, rfl⟩ h
    exact c.valid huv (e.injective h)
  · intro hij
    by_contra hne
    push_neg at hne
    have hik : i ≠ e.symm j := by
      intro h
      apply hij
      rw [h]
      simp
    have hcol : G.Colorable (Fintype.card {x : Fin n // x ≠ e.symm j}) := by
      refine SimpleGraph.Coloring.colorable (SimpleGraph.Coloring.mk
        (fun v => if h : c v = e.symm j then ⟨i, hik⟩ else ⟨c v, h⟩) ?_)
      intro v w hvw
      have h1 := c.valid hvw
      by_cases hv : c v = e.symm j <;> by_cases hw : c w = e.symm j
      · exact absurd (hv.trans hw.symm) h1
      · simp only [hv, hw, dif_pos, dif_neg, not_false_eq_true, ne_eq, Subtype.mk.injEq]
        intro h
        exact hne w v hvw.symm h.symm (by rw [hv]; simp)
      · simp only [hv, hw, dif_pos, dif_neg, not_false_eq_true, ne_eq, Subtype.mk.injEq]
        intro h
        exact hne v w hvw h (by rw [hw]; simp)
      · simp only [hv, hw, dif_pos, dif_neg, not_false_eq_true, ne_eq, Subtype.mk.injEq]
        exact h1
    have hcard : Fintype.card {x : Fin n // x ≠ e.symm j} = n - 1 := by
      simp [Fintype.card_subtype_compl]
    rw [hcard] at hcol
    have hle := hcol.chromaticNumber_le
    have hpos : 0 < n := Fin.pos i
    have h2 : (n : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) := hn.trans hle
    have h3 : n ≤ n - 1 := by exact_mod_cast h2
    omega
