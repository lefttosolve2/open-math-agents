import OMAStatements.S_mo_152578

/-!
# Proof for MO 152578

Given an optimal `n`-coloring `c` of `G` and a permutation `e` of `Fin n`:
- Any edge `(u, v)` with `c u = i` and `e (c v) = j` satisfies `c u ≠ c v`, hence `e i ≠ j`.
- Conversely, if `e i ≠ j`, let `j' = e.symm j ≠ i`. If no edge joined colors `i` and `j'`,
  merging colors `i` and `j'` would yield a proper `(n - 1)`-coloring, contradicting
  `n ≤ G.chromaticNumber`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_152578.main := by
  intro V G n c e hn i j
  constructor
  · rintro ⟨u, v, huv, rfl, rfl⟩ hij
    exact c.valid huv (e.injective hij)
  · intro hij
    by_contra hnone
    push Not at hnone
    let j' : Fin n := e.symm j
    have hij' : j' ≠ i := by
      intro h
      apply hij
      simpa [j'] using congrArg e h.symm
    let S := {x : Fin n // x ≠ i}
    have hcard : Fintype.card S = n - 1 := by
      simp [S, Fintype.card_subtype_compl]
    let toFin : S ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hcard
    let c' : G.Coloring (Fin (n - 1)) := SimpleGraph.Coloring.mk
      (fun v => toFin (if hv : c v = i then ⟨j', hij'⟩ else ⟨c v, hv⟩))
      (by
        intro u v huv hEq
        have hEq' := congrArg Subtype.val (toFin.injective hEq)
        by_cases hu : c u = i <;> by_cases hv : c v = i
        · exact c.valid huv (hu.trans hv.symm)
        · simp only [dif_pos hu, dif_neg hv] at hEq'
          dsimp [j'] at hEq'
          exact hnone u v huv hu (by rw [← hEq', e.apply_symm_apply])
        · simp only [dif_neg hu, dif_pos hv] at hEq'
          dsimp [j'] at hEq'
          exact hnone v u huv.symm hv (by rw [hEq', e.apply_symm_apply])
        · simp only [dif_neg hu, dif_neg hv] at hEq'
          exact c.valid huv hEq')
    have hle : (n : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) :=
      hn.trans (SimpleGraph.Colorable.chromaticNumber_le ⟨c'⟩)
    have hnat : n ≤ n - 1 := ENat.natCast_le_natCast.mp hle
    have hpos : 0 < n := Nat.zero_lt_of_lt i.isLt
    omega
