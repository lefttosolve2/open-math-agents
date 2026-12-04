import OMAReductions.R_oeis_a253809_R1

-- Step oeis-a253809.R1.H1: hypothesis H1 of reduction oeis-a253809.R1

open OMA.S_oeis_a253809

private def isOM (x y z : ℕ) : Bool :=
  decide (0 < x) && decide (x ≤ y) && decide (y ≤ z) &&
    (x ^ 2 + y ^ 2 + z ^ 2 == 3 * x * y * z)

private lemma isOM_iff (x y z : ℕ) : isOM x y z = true ↔ IsOrderedMarkoff x y z := by
  simp [isOM, IsOrderedMarkoff, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

private def checkAll : Bool :=
  (List.range 26).all fun z =>
    (List.range (z + 1)).all fun y =>
      (List.range (y + 1)).all fun x =>
        if !isOM x y z then true else
        (List.range (z + 1)).all fun y' =>
          (List.range (y' + 1)).all fun x' =>
            !isOM x' y' z || (decide (x = x') && decide (y = y'))

private lemma checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a253809_R1.H1 := by
  intro x y x' y' z hz h1 h2
  have hxy : x ≤ y := h1.2.1
  have hyz : y ≤ z := h1.2.2.1
  have hxy' : x' ≤ y' := h2.2.1
  have hyz' : y' ≤ z := h2.2.2.1
  have h1b : isOM x y z = true := (isOM_iff x y z).mpr h1
  have h2b : isOM x' y' z = true := (isOM_iff x' y' z).mpr h2
  have hc := List.all_eq_true.mp checkAll_ok z (List.mem_range.mpr (by omega))
  have hc1 := List.all_eq_true.mp hc y (List.mem_range.mpr (by omega))
  have hc2 := List.all_eq_true.mp hc1 x (List.mem_range.mpr (by omega))
  simp only [h1b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc2
  have hc3 := List.all_eq_true.mp hc2 y' (List.mem_range.mpr (by omega))
  have hc4 := List.all_eq_true.mp hc3 x' (List.mem_range.mpr (by omega))
  simp only [h2b, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc4
  exact hc4
