import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R2

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R2
-- Credit: @joffewilliam
-- Any two of the three points are distinct and determine the line, hence the triple.

open EuclideanGeometry Finset
open scoped Classical Affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R2.H1 := by
  intro S S1 S2 S3 hdis T' hinj hmem
  obtain ⟨_, d13, d23⟩ := hdis
  have det : ∀ e ∈ T', ∀ f ∈ T', ∀ x y : ℝ², x ≠ y →
      x ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] → y ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] →
      x ∈ line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)] → y ∈ line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)] →
      e = f := by
    intro e he f hf x y hxy a b c d
    apply hinj he hf
    show line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)]
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne a b hxy).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne c d hxy)
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun e => ((e.1 : ℝ²), (e.2.1 : ℝ²)))
      (fun e he => Finset.mem_product.2 ⟨(hmem e he).1, (hmem e he).2.1⟩) ?_
    intro e he f hf h
    have h1 : (e.1 : ℝ²) = (f.1 : ℝ²) := congrArg Prod.fst h
    have h2 : (e.2.1 : ℝ²) = (f.2.1 : ℝ²) := congrArg Prod.snd h
    apply hinj he hf
    show line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)]
    rw [h1, h2]
  · rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun e => ((e.1 : ℝ²), (e.2.2 : ℝ²)))
      (fun e he => Finset.mem_product.2 ⟨(hmem e he).1, (hmem e he).2.2.1⟩) ?_
    intro e he f hf h
    have h1 : (e.1 : ℝ²) = (f.1 : ℝ²) := congrArg Prod.fst h
    have h2 : (e.2.2 : ℝ²) = (f.2.2 : ℝ²) := congrArg Prod.snd h
    have ne : (e.1 : ℝ²) ≠ (e.2.2 : ℝ²) := fun c =>
      Finset.disjoint_left.1 d13 (hmem e he).1 (by rw [c]; exact (hmem e he).2.2.1)
    exact det e he f hf _ _ ne (left_mem_affineSpan_pair _ _ _) (hmem e he).2.2.2
      (by rw [h1]; exact left_mem_affineSpan_pair _ _ _)
      (by rw [h2]; exact (hmem f hf).2.2.2)
  · rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun e => ((e.2.1 : ℝ²), (e.2.2 : ℝ²)))
      (fun e he => Finset.mem_product.2 ⟨(hmem e he).2.1, (hmem e he).2.2.1⟩) ?_
    intro e he f hf h
    have h1 : (e.2.1 : ℝ²) = (f.2.1 : ℝ²) := congrArg Prod.fst h
    have h2 : (e.2.2 : ℝ²) = (f.2.2 : ℝ²) := congrArg Prod.snd h
    have ne : (e.2.1 : ℝ²) ≠ (e.2.2 : ℝ²) := fun c =>
      Finset.disjoint_left.1 d23 (hmem e he).2.1 (by rw [c]; exact (hmem e he).2.2.1)
    exact det e he f hf _ _ ne (right_mem_affineSpan_pair _ _ _) (hmem e he).2.2.2
      (by rw [h1]; exact right_mem_affineSpan_pair _ _ _)
      (by rw [h2]; exact (hmem f hf).2.2.2)
