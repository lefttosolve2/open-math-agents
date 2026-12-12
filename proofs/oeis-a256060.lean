import OMAStatements.S_oeis_a256060

open OMA.S_oeis_a256060

/-- A convex lattice 12-gon with pairwise non-parallel edges of squared length at most 10
and doubled area 155, larger than the listed value a(10) = 153. -/
def OMA.P : Fin (9 + 3) → ℤ × ℤ :=
  ![(0, 0), (3, 0), (6, 1), (7, 3), (7, 6), (6, 8), (5, 9), (2, 10), (0, 9), (-2, 7),
    (-3, 4), (-2, 1)]

theorem OMA.P_dido : IsDidoPolygon 10 OMA.P := by
  refine ⟨by decide, by decide, ?_⟩
  intro i j hij h1 h2
  rw [Set.disjoint_left]
  rintro ⟨x, y⟩ ⟨a, b, ha, hb, hab, hx⟩ ⟨c, d, hc, hd, hcd, hy⟩
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact absurd (by decide) h1
    | exact absurd (by decide) h2
    | (simp [OMA.P] at hx hy
       obtain ⟨hx1, hx2⟩ := hx
       obtain ⟨hy1, hy2⟩ := hy
       linarith)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a256060.main) := by
  intro h
  have h10 := (h 10).2
  have hmem : (155 : ℕ) ∈ insert 0 {A : ℕ | ∃ (m : ℕ) (v : Fin (m + 3) → ℤ × ℤ),
      IsDidoPolygon ((10 : Fin 17) : ℕ) v ∧ twiceArea v = A} :=
    Or.inr ⟨9, OMA.P, OMA.P_dido, by decide⟩
  have := h10 hmem
  revert this
  decide
