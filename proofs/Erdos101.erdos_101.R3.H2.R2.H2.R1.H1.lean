import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R3.H2.R2.H2.R1.H1`

Selecting one `G`-triangle on each four-point line produces a family of pairwise
edge-disjoint triangles (since any two distinct points uniquely determine their
four-point line), whence `farFromTriangleFree_of_disjoint_triangles` yields
`G.FarFromTriangleFree ε`.
-/

namespace Erdos101R3H2R2H2R1H1

open EuclideanGeometry SimpleGraph
open scoped Classical

private lemma line_eq_of_four {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {p q : T}
    (hp : (p : ℝ²) ∈ L) (hq : (q : ℝ²) ∈ L) (hne : p ≠ q) :
    line[ℝ, (p : ℝ²), (q : ℝ²)] = L := by
  obtain ⟨⟨_, _, _, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq (Subtype.val_injective.ne hne)

private lemma four_lines_finite (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  apply (T.finite_toSet.image2 (fun p q => line[ℝ, p, q]) T.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

end Erdos101R3H2R2H2R1H1

open EuclideanGeometry SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1.H1 := by
  intro T G ε hdense hcover
  have hfin := Erdos101R3H2R2H2R1H1.four_lines_finite T
  let lines := hfin.toFinset
  have hmem (l : lines) : l.val ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
    hfin.mem_toFinset.mp l.prop
  choose tri hcliq hon using fun l : lines => hcover l.val (hmem l)
  have huniq : ∀ {i j : lines} {p q : T}, p ∈ tri i → q ∈ tri i →
      p ∈ tri j → q ∈ tri j → p ≠ q → i = j := by
    intro i j p q hp hq hp' hq' hne
    apply Subtype.ext
    exact (Erdos101R3H2R2H2R1H1.line_eq_of_four (hmem i) (hon i p hp) (hon i q hq) hne).symm.trans
      (Erdos101R3H2R2H2R1H1.line_eq_of_four (hmem j) (hon j p hp') (hon j q hq') hne)
  have hinj : Function.Injective tri := by
    intro i j heq
    have hcard := (mem_cliqueFinset_iff.mp (hcliq i)).2
    obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp (show 1 < (tri i).card by omega)
    exact huniq hp hq (heq ▸ hp) (heq ▸ hq) hne
  let fam := Finset.univ.image tri
  apply farFromTriangleFree_of_disjoint_triangles fam
  · intro A hA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    exact hcliq i
  · intro A hA B hB hne p hp q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    by_contra hpq
    exact hne (congrArg tri (huniq hp.1 hq.1 hp.2 hq.2 hpq))
  · simpa [fam, Finset.card_image_of_injective _ hinj, lines,
      Set.ncard_eq_toFinset_card _ hfin] using hdense
