import OMAStatements.S_mo_252461
import Mathlib

/-!
Continuity: on the closed quadrant the four linear pieces agree on the lines `2y = x`, `y = x`
and `y = 2x`, so `p ↦ squarePower (max p.1 0, max p.2 0)` is continuous (`Continuous.if_le`)
and equals `squarePower` on the square. The image is computed piecewise: each of the four
triangles of `T` cut out by the diagonals has an explicit linear preimage; on the boundaries the
branches agree, which `linarith` checks in every branch.
-/

open Set OMA.S_mo_252461 in
theorem OMA.solution : type_of% @OMA.S_mo_252461.main := by
  have hsp : ∀ x y : ℝ, squarePower (x, y) = if y ≤ x then
      (if 2 * y ≤ x then (x, 4 * y - x) else (3 * x - 4 * y, x))
    else (if y ≤ 2 * x then (-y, 4 * x - 3 * y) else (y - 4 * x, -y)) := fun _ _ => rfl
  have key : ∀ u v : ℝ × ℝ → ℝ, Continuous u → Continuous v → (∀ p, 0 ≤ u p) →
      Continuous (fun p => squarePower (u p, v p)) := by
    intro u v hu hv hu0
    show Continuous fun p => if v p ≤ u p then
      (if 2 * v p ≤ u p then (u p, 4 * v p - u p) else (3 * u p - 4 * v p, u p))
      else (if v p ≤ 2 * u p then (-v p, 4 * u p - 3 * v p) else (v p - 4 * u p, -v p))
    refine Continuous.if_le ?_ ?_ hv hu ?_
    · refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) hu ?_
      intro p (h : 2 * v p = u p)
      rw [Prod.mk.injEq]
      constructor <;> linarith
    · refine Continuous.if_le (by fun_prop) (by fun_prop) hv (by fun_prop) ?_
      intro p (h : v p = 2 * u p)
      rw [Prod.mk.injEq]
      constructor <;> linarith
    · intro p (h : v p = u p)
      have h0 := hu0 p
      split_ifs <;> (rw [Prod.mk.injEq]; constructor <;> linarith)
  dsimp only
  refine ⟨?_, ?_, by simp [hsp], ?_⟩
  · refine (key (fun p => max p.1 0) (fun p => max p.2 0) (by fun_prop) (by fun_prop)
      (fun _ => le_max_right _ _)).continuousOn.congr ?_
    rintro ⟨x, y⟩ ⟨⟨hx0, -⟩, ⟨hy0, -⟩⟩
    show squarePower (x, y) = squarePower (max x 0, max y 0)
    rw [max_eq_left hx0, max_eq_left hy0]
  · apply Subset.antisymm
    · rintro _ ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, rfl⟩
      rw [hsp]
      split_ifs <;> exact mk_mem_prod (mem_Icc.mpr ⟨by linarith, by linarith⟩)
        (mem_Icc.mpr ⟨by linarith, by linarith⟩)
    · rintro ⟨a, b⟩ ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩
      rcases le_total a b with hab | hab <;> rcases le_total b (-a) with h2 | h2
      · refine ⟨((b - 3 * a) / 4, -a), mk_mem_prod (mem_Icc.mpr ⟨by linarith, by linarith⟩)
          (mem_Icc.mpr ⟨by linarith, by linarith⟩), ?_⟩
        rw [hsp]
        split_ifs <;> (rw [Prod.mk.injEq]; constructor <;> linarith)
      · refine ⟨(b, (3 * b - a) / 4), mk_mem_prod (mem_Icc.mpr ⟨by linarith, by linarith⟩)
          (mem_Icc.mpr ⟨by linarith, by linarith⟩), ?_⟩
        rw [hsp]
        split_ifs <;> (rw [Prod.mk.injEq]; constructor <;> linarith)
      · refine ⟨((-a - b) / 4, -b), mk_mem_prod (mem_Icc.mpr ⟨by linarith, by linarith⟩)
          (mem_Icc.mpr ⟨by linarith, by linarith⟩), ?_⟩
        rw [hsp]
        split_ifs <;> (rw [Prod.mk.injEq]; constructor <;> linarith)
      · refine ⟨(a, (a + b) / 4), mk_mem_prod (mem_Icc.mpr ⟨by linarith, by linarith⟩)
          (mem_Icc.mpr ⟨by linarith, by linarith⟩), ?_⟩
        rw [hsp]
        split_ifs <;> (rw [Prod.mk.injEq]; constructor <;> linarith)
  · rintro t ⟨ht0, ht1⟩
    rw [hsp, hsp]
    split_ifs <;> (rw [Prod.mk.injEq]; constructor <;> linarith)
