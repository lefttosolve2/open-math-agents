import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R2

/-!
# Companion triples of a pencil of four-point lines are pairwise distinct

For a finite set `V` of points in `ℝ²` and a point `p ∈ V`, each four-point line `L` through `p`
contributes the companion set `(V ∩ L) \ {p}`, which has exactly `3` elements because `L` carries
exactly four points of `V`. Two distinct such lines `L₁ ≠ L₂` cannot contribute the same triple:
any companion `x` is different from `p` and lies on both lines, so `L₁ = line[p,x] = L₂` by
uniqueness of the line through two distinct points.

This is the second hypothesis of `Erdos101.erdos_101.R5.H2.R5.H2.R1.H2.R2`.
-/

open EuclideanGeometry
open scoped Classical Finset

open OMA.R_Erdos101_erdos_101_R5 (four_lines_finite four_points line_through)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R2.H2 := by
  intro V p hp
  dsimp only
  set Ls : Finset (AffineSubspace ℝ ℝ²) :=
    (four_lines_finite V).toFinset.filter (fun L => p ∈ L) with hLs
  set comp : AffineSubspace ℝ ℝ² → Finset ℝ² :=
    fun L => (V.filter (fun x => x ∈ L)).erase p with hcomp
  have hmem : ∀ L ∈ Ls, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L hL =>
    (four_lines_finite V).mem_toFinset.mp (Finset.mem_filter.mp hL).1
  have hpc : ∀ L ∈ Ls, p ∈ L := fun L hL => (Finset.mem_filter.mp hL).2
  have hcard3 : ∀ L ∈ Ls, (comp L).card = 3 := by
    intro L hL
    have hpmem : p ∈ V.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hp, hpc L hL⟩
    have hc : comp L = (V.filter (fun x => x ∈ L)).erase p := rfl
    rw [hc, Finset.card_erase_of_mem hpmem, four_points (hmem L hL)]
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_iff]
    intro L₁ hL₁ L₂ hL₂ heq
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcard3 L₁ hL₁]; norm_num)
    have hx₂ : x ∈ comp L₂ := heq ▸ hx
    have hxne : x ≠ p := (Finset.mem_erase.mp hx).1
    have hxL₁ : x ∈ L₁ := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
    have hxL₂ : x ∈ L₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hx₂).2).2
    have h₁ : line[ℝ, p, x] = L₁ :=
      line_through (hmem L₁ hL₁) (hpc L₁ hL₁) hxL₁ (Ne.symm hxne)
    have h₂ : line[ℝ, p, x] = L₂ :=
      line_through (hmem L₂ hL₂) (hpc L₂ hL₂) hxL₂ (Ne.symm hxne)
    exact hne (h₁.symm.trans h₂)
  · intro T hT
    obtain ⟨L, hL, hLT⟩ := Finset.mem_image.mp hT
    rw [← hLT]
    exact hcard3 L hL
