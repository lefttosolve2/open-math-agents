import OMAStatements.S_mo_252461
import Mathlib

open Set

/-- The same four linear pieces evaluated at `(|x|, |y|)`; this extension is continuous on the
whole plane and agrees with `squarePower` on the first quadrant. -/
theorem OMA.sqAux_continuous : Continuous (fun p : ℝ × ℝ =>
    if |p.2| ≤ |p.1| then
      (if 2 * |p.2| ≤ |p.1| then (|p.1|, 4 * |p.2| - |p.1|) else (3 * |p.1| - 4 * |p.2|, |p.1|))
    else
      (if |p.2| ≤ 2 * |p.1| then (-|p.2|, 4 * |p.1| - 3 * |p.2|)
        else (|p.2| - 4 * |p.1|, -|p.2|))) := by
  refine Continuous.if_le ?_ ?_ (by fun_prop) (by fun_prop) ?_
  · refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
    intro p h
    refine Prod.ext ?_ ?_ <;> dsimp only <;> linarith
  · refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
    intro p h
    refine Prod.ext ?_ ?_ <;> dsimp only <;> linarith
  · intro p h
    have h1 := abs_nonneg p.1
    have h2 := abs_nonneg p.2
    split_ifs <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_252461.main := by
  intro S T
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine OMA.sqAux_continuous.continuousOn.congr ?_
    rintro ⟨x, y⟩ hp
    obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ : (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1) := hp
    simp only [OMA.S_mo_252461.squarePower, abs_of_nonneg hx0, abs_of_nonneg hy0]
  · apply Set.Subset.antisymm
    · rintro _ ⟨⟨x, y⟩, hp, rfl⟩
      obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ : (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1) := hp
      show OMA.S_mo_252461.squarePower (x, y) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
      simp only [OMA.S_mo_252461.squarePower]
      split_ifs <;> simp only [Set.mem_prod, Set.mem_Icc] <;>
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨a, b⟩ hab
      obtain ⟨⟨ha0, ha1⟩, hb0, hb1⟩ : (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) := hab
      rcases le_or_gt (-b) a with h1 | h1
      · rcases le_or_gt b a with h2 | h2
        · refine ⟨(a, (a + b) / 4), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
          simp only [OMA.S_mo_252461.squarePower]
          split_ifs <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> linarith
        · refine ⟨(b, (3 * b - a) / 4),
            ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
          simp only [OMA.S_mo_252461.squarePower]
          split_ifs <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> linarith
      · rcases le_or_gt a b with h2 | h2
        · refine ⟨((b - 3 * a) / 4, -a),
            ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
          simp only [OMA.S_mo_252461.squarePower]
          split_ifs <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> linarith
        · refine ⟨((-b - a) / 4, -b),
            ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
          simp only [OMA.S_mo_252461.squarePower]
          split_ifs <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> linarith
  · simp [OMA.S_mo_252461.squarePower]
  · rintro t ⟨ht0, ht1⟩
    simp only [OMA.S_mo_252461.squarePower]
    split_ifs <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> linarith
