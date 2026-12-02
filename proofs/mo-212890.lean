import OMAStatements.S_mo_212890

/-!
# Proof of MO 212890: Three parallelograms cover the planar simplex

We prove `OMA.S_mo_212890.triangle = p0 ∪ p1 ∪ p2` by showing both inclusions explicitly:
- Any point in `p0`, `p1`, or `p2` has coordinates `x ≥ 0`, `y ≥ 0`, `x + y ≤ 1`.
- Any point `(x, y) ∈ triangle` falls into:
  - `p0` with `(s, t) = (2x, 2y)` if `x ≤ 1/2` and `y ≤ 1/2`,
  - `p1` with `(s, t) = (2(1 - x - y), 2y)` if `x > 1/2`,
  - `p2` with `(s, t) = (2x, 2(1 - x - y))` if `y > 1/2`.
-/

open OMA.S_mo_212890

theorem OMA.solution : type_of% @OMA.S_mo_212890.main := by
  ext ⟨x, y⟩
  simp only [triangle, p0, p1, p2, Set.mem_union, Set.mem_setOf_eq, Set.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy, hxy⟩
    by_cases hx2 : x ≤ 1 / 2
    · by_cases hy2 : y ≤ 1 / 2
      · left; left
        exact ⟨2 * x, ⟨by linarith, by linarith⟩, 2 * y, ⟨by linarith, by linarith⟩, by ring, by ring⟩
      · right
        exact ⟨2 * x, ⟨by linarith, by linarith⟩, 2 * (1 - x - y), ⟨by linarith, by linarith⟩, by ring, by ring⟩
    · left; right
      exact ⟨2 * (1 - x - y), ⟨by linarith, by linarith⟩, 2 * y, ⟨by linarith, by linarith⟩, by ring, by ring⟩
  · rintro ((⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl, rfl⟩ |
             ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl, rfl⟩) |
             ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl, rfl⟩)
    · exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
