import OMAStatements.S_arxiv_2002_11999
import Mathlib

/-!
An explicit bijection with the grid `{0..a} × {0..b}`. A grid point `(x, y)` with `x ≤ y` is sent
to `(x, y - x, x)`, and one with `x > y` to `(y, (b - y) + (x - y), y)`: the points with
`min x y = i` form a hook of `a + b - 2 i + 1` cells, which is the number of critical points whose
first and last coordinates are `i`. The map is injective on the grid and its image is the set of
critical points, so that set has `(a + 1) * (b + 1)` elements.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_11999.main := by
  intro a b
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℕ → ℕ × ℕ × ℕ, ∀ x y, F (x, y)
      = if x ≤ y then (x, y - x, x) else (y, (b - y) + (x - y), y) :=
    ⟨fun q => if q.1 ≤ q.2 then (q.1, q.2 - q.1, q.1)
      else (q.2, (b - q.2) + (q.1 - q.2), q.2), fun x y => rfl⟩
  have hmem : ∀ x y, (x, y) ∈ ((Finset.range (a + 1) ×ˢ Finset.range (b + 1) : Finset (ℕ × ℕ))
      : Set (ℕ × ℕ)) ↔ x ≤ a ∧ y ≤ b := by
    intro x y
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    show x < a + 1 ∧ y < b + 1 ↔ x ≤ a ∧ y ≤ b
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
  have himg : OMA.S_arxiv_2002_11999.criticalPoints a b
      = F '' ((Finset.range (a + 1) ×ˢ Finset.range (b + 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    ext ⟨i, j, k⟩
    constructor
    · intro h
      obtain ⟨h1, h2, h3, h4⟩ : i ≤ a ∧ k ≤ b ∧ i + j + k ≤ a + b ∧ i = k := h
      subst h4
      by_cases hj : j ≤ b - i
      · refine ⟨(i, i + j), (hmem _ _).mpr ⟨h1, by omega⟩, ?_⟩
        rw [hF, if_pos (by omega), show i + j - i = j by omega]
      · refine ⟨(i + (j - (b - i)), i), (hmem _ _).mpr ⟨by omega, h2⟩, ?_⟩
        rw [hF, if_neg (by omega), show b - i + (i + (j - (b - i)) - i) = j by omega]
    · rintro ⟨⟨x, y⟩, hxy, hxyF⟩
      obtain ⟨hx, hy⟩ := (hmem x y).mp hxy
      rw [hF] at hxyF
      show i ≤ a ∧ k ≤ b ∧ i + j + k ≤ a + b ∧ i = k
      by_cases hle : x ≤ y
      · rw [if_pos hle, Prod.mk.injEq, Prod.mk.injEq] at hxyF
        obtain ⟨e1, e2, e3⟩ := hxyF
        exact ⟨by omega, by omega, by omega, by omega⟩
      · rw [if_neg hle, Prod.mk.injEq, Prod.mk.injEq] at hxyF
        obtain ⟨e1, e2, e3⟩ := hxyF
        exact ⟨by omega, by omega, by omega, by omega⟩
  have hinj : Set.InjOn F
      ((Finset.range (a + 1) ×ˢ Finset.range (b + 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' h
    obtain ⟨hx, hy⟩ := (hmem x y).mp hxy
    obtain ⟨hx', hy'⟩ := (hmem x' y').mp hxy'
    rw [hF, hF] at h
    rw [Prod.mk.injEq]
    by_cases c1 : x ≤ y <;> by_cases c2 : x' ≤ y'
    · rw [if_pos c1, if_pos c2, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨e1, e2, e3⟩ := h
      exact ⟨by omega, by omega⟩
    · rw [if_pos c1, if_neg c2, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨e1, e2, e3⟩ := h
      exact ⟨by omega, by omega⟩
    · rw [if_neg c1, if_pos c2, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨e1, e2, e3⟩ := h
      exact ⟨by omega, by omega⟩
    · rw [if_neg c1, if_neg c2, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨e1, e2, e3⟩ := h
      exact ⟨by omega, by omega⟩
  rw [himg, Set.InjOn.ncard_image hinj, Set.ncard_coe_finset, Finset.card_product,
    Finset.card_range, Finset.card_range]
