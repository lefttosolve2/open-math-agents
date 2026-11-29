import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R3
-- Credit: @joffewilliam
-- With the middle point fixed, either of the other two points determines the line, hence the triple.

open EuclideanGeometry MvPolynomial
open scoped Classical Affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3.H2 := by
  intro W1 W2 W3 d12 _ d23 T hmem hinj q hq
  have hline : ∀ e ∈ T.filter (fun e => e.2.1 = q), ∀ x y : ℝ², x ≠ y →
      x ∈ line[ℝ, e.1, e.2.1] → y ∈ line[ℝ, e.1, e.2.1] →
      line[ℝ, e.1, e.2.1] = line[ℝ, x, y] := by
    intro e _ x y hxy hx hy
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy).symm
  constructor
  · refine Finset.card_le_card_of_injOn (fun e => e.1)
      (fun e he => (hmem e (Finset.mem_filter.1 he).1).1) ?_
    intro e he f hf h
    have h' : e.1 = f.1 := h
    have a := Finset.mem_filter.1 he
    have b := Finset.mem_filter.1 hf
    apply hinj a.1 b.1
    show line[ℝ, e.1, e.2.1] = line[ℝ, f.1, f.2.1]
    rw [h', a.2, b.2]
  · refine Finset.card_le_card_of_injOn (fun e => e.2.2)
      (fun e he => (hmem e (Finset.mem_filter.1 he).1).2.2.1) ?_
    intro e he f hf h
    have h' : e.2.2 = f.2.2 := h
    have a := Finset.mem_filter.1 he
    have b := Finset.mem_filter.1 hf
    have ne : q ≠ e.2.2 := fun c =>
      Finset.disjoint_left.1 d23 hq (by rw [c]; exact (hmem e a.1).2.2.1)
    have e1 : line[ℝ, e.1, e.2.1] = line[ℝ, q, e.2.2] :=
      hline e he q e.2.2 ne (by rw [← a.2]; exact right_mem_affineSpan_pair _ _ _)
        (hmem e a.1).2.2.2
    have e2 : line[ℝ, f.1, f.2.1] = line[ℝ, q, e.2.2] :=
      hline f hf q e.2.2 ne (by rw [← b.2]; exact right_mem_affineSpan_pair _ _ _)
        (by rw [h']; exact (hmem f b.1).2.2.2)
    apply hinj a.1 b.1
    exact e1.trans e2.symm
