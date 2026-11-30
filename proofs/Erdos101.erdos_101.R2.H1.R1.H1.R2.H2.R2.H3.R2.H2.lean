import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R2

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R2
-- Credit: @joffewilliam
-- With one of the first two points fixed, the other determines the line, hence the triple.

open EuclideanGeometry Finset
open scoped Classical Affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R2.H2 := by
  intro S S1 S2 S3 T' hinj hmem p
  constructor
  · refine Finset.card_le_card_of_injOn (fun e => (e.2.1 : ℝ²))
      (fun e he => (hmem e (Finset.mem_filter.1 he).1).2.1) ?_
    intro e he f hf h
    have h' : (e.2.1 : ℝ²) = (f.2.1 : ℝ²) := h
    have a := Finset.mem_filter.1 he
    have b := Finset.mem_filter.1 hf
    apply hinj a.1 b.1
    show line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)]
    rw [h', a.2, b.2]
  · refine Finset.card_le_card_of_injOn (fun e => (e.1 : ℝ²))
      (fun e he => (hmem e (Finset.mem_filter.1 he).1).1) ?_
    intro e he f hf h
    have h' : (e.1 : ℝ²) = (f.1 : ℝ²) := h
    have a := Finset.mem_filter.1 he
    have b := Finset.mem_filter.1 hf
    apply hinj a.1 b.1
    show line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)]
    rw [h', a.2, b.2]
