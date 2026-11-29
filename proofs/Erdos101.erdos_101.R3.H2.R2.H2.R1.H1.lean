import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1
import Mathlib

open EuclideanGeometry SimpleGraph
open scoped Classical

private lemma four_lines_finite45007 (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  apply (T.finite_toSet.image2 (fun p q => line[ℝ, p, q]) T.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma determined45007 {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {p q : T}
    (hp : (p : ℝ²) ∈ L) (hq : (q : ℝ²) ∈ L) (hne : p ≠ q) :
    line[ℝ, (p : ℝ²), (q : ℝ²)] = L := by
  obtain ⟨⟨_, _, _, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq (Subtype.val_injective.ne hne)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1.H1 := by
  intro T G ε dense cover
  let lines := (four_lines_finite45007 T).toFinset
  have membership (l : lines) := (four_lines_finite45007 T).mem_toFinset.mp l.prop
  choose triangle clique onLine using fun l : lines => cover l.val (membership l)
  have common {i j : lines} {p q : T} (hp : p ∈ triangle i) (hq : q ∈ triangle i)
      (hp' : p ∈ triangle j) (hq' : q ∈ triangle j) (ne : p ≠ q) : i = j :=
    Subtype.ext <| (determined45007 (membership i) (onLine i p hp) (onLine i q hq) ne).symm.trans
      (determined45007 (membership j) (onLine j p hp') (onLine j q hq') ne)
  have inject : Function.Injective triangle := by
    intro i j eq
    have size := (mem_cliqueFinset_iff.mp (clique i)).2
    obtain ⟨p, hp, q, hq, ne⟩ := Finset.one_lt_card.mp (show 1 < (triangle i).card by omega)
    exact common hp hq (eq ▸ hp) (eq ▸ hq) ne
  let family := Finset.univ.image triangle
  apply farFromTriangleFree_of_disjoint_triangles family
  · intro A hA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    exact clique i
  · intro A hA B hB ne p hp q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    by_contra hpq
    exact ne (congrArg triangle (common hp.1 hq.1 hp.2 hq.2 hpq))
  · simpa [family, Finset.card_image_of_injective _ inject, lines,
      Set.ncard_eq_toFinset_card _ (four_lines_finite45007 T)] using dense
