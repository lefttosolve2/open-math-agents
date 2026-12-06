import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R3

/-!
# Fixed-slope pencil bound for the Erdős 101 sparse-core reduction

The target is H1 of the merged reduction by parker-spec, commit ca81bdb17d7a10047ca57f45fc6f0605804ff99f.
Each selected line is a level set of the same affine functional. Its trace has four points by
the native four_card lemma from the merged R3.H2.R2 reduction by Mapika.
-/

namespace Erdos101ParallelPencils

open EuclideanGeometry
open scoped BigOperators Classical

private lemma lineMap_coordinate (p q : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q t) i = p i + t * (q i - p i) := by
  simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, add_comm]

private lemma mem_line_iff_level (m : ℝ) {p q x : ℝ²} (hpq : p ≠ q)
    (same : p 1 - m * p 0 = q 1 - m * q 0) :
    x ∈ line[ℝ, p, q] ↔ x 1 - m * x 0 = p 1 - m * p 0 := by
  have atParam (t : ℝ) :
      (AffineMap.lineMap p q t) 1 - m * (AffineMap.lineMap p q t) 0 =
        p 1 - m * p 0 := by
    simp only [lineMap_coordinate]
    linear_combination -t * same
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    exact atParam t
  · intro hx
    have hsep : q 0 - p 0 ≠ 0 := by
      intro h
      have h0 : p 0 = q 0 := by linarith
      have h1 : p 1 = q 1 := by rw [h0] at same; linarith
      apply hpq
      ext i
      fin_cases i
      · exact h0
      · exact h1
    let t := (x 0 - p 0) / (q 0 - p 0)
    have h0 : (AffineMap.lineMap p q t) 0 = x 0 := by
      rw [lineMap_coordinate]
      dsimp only [t]
      rw [div_mul_cancel₀ _ hsep]
      ring
    have h1 : (AffineMap.lineMap p q t) 1 = x 1 := by
      have ht := (atParam t).trans hx.symm
      rw [h0] at ht
      linarith
    refine ⟨t, ?_⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1


/-- At a fixed slope, the four-point traces are disjoint subsets of the ambient point set. -/
theorem card_parallel_lines_le (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (valid : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (m : ℝ) :
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S,
      p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - m * p 0 = q 1 - m * q 0)).card ≤ S.card := by
  let pencil := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S,
    p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - m * p 0 = q 1 - m * q 0)
  let trace (L : AffineSubspace ℝ ℝ²) := S.filter (fun x => x ∈ L)
  have level (L : AffineSubspace ℝ ℝ²) (hL : L ∈ pencil) :
      ∃ b : ℝ, ∀ x : ℝ², x ∈ L ↔ x 1 - m * x 0 = b := by
    obtain ⟨hLA, p, _, q, _, hp, hq, hpq, heq⟩ := Finset.mem_filter.mp hL
    have hspan : line[ℝ, p, q] = L := by
      obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := valid L hLA
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq
    exact ⟨p 1 - m * p 0, fun x => hspan ▸ mem_line_iff_level m (x := x) hpq heq⟩
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint trace := by
    intro L hL K hK hne
    change Disjoint (trace L) (trace K)
    rw [Finset.disjoint_left]
    intro x hxL hxK
    obtain ⟨b, hb⟩ := level L hL
    obtain ⟨c, hc⟩ := level K hK
    have hbc : b = c :=
      ((hb x).mp (Finset.mem_filter.mp hxL).2).symm.trans
        ((hc x).mp (Finset.mem_filter.mp hxK).2)
    apply hne
    exact AffineSubspace.ext (fun x => by rw [hb, hc, hbc])
  have hcard : ∀ L ∈ pencil, (trace L).card = 4 := fun L hL =>
    OMA.R_Erdos101_erdos_101_R3_H2_R2.four_card (valid L (Finset.mem_filter.mp hL).1)
  have hsub : pencil.biUnion trace ⊆ S := by
    intro x hx
    obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxL).1
  calc
    4 * pencil.card = ∑ L ∈ pencil, (trace L).card := by
      rw [Finset.sum_const_nat hcard, Nat.mul_comm]
    _ = (pencil.biUnion trace).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub

end Erdos101ParallelPencils

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R3.H1 := by
  intro S A valid
  exact ⟨Erdos101ParallelPencils.card_parallel_lines_le S A valid 2,
    Erdos101ParallelPencils.card_parallel_lines_le S A valid (-2)⟩
