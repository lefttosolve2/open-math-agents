import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R3
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
Color the anchors independently with four colors. On each four-point line the four
disjoint witness sets prescribe colors on at most sixteen anchors. At least one in every
`4 ^ 16` colorings realizes a fixed ordering of the four points. Double-counting
line–coloring pairs gives one coloring that works for the required number of lines.
-/

open EuclideanGeometry Finset
open scoped Classical

namespace LoadedAnchorColoring

/-- Fixing colors on at most sixteen inputs loses at most a factor of `4 ^ 16`. -/
private theorem count_extensions {X : Type*} [DecidableEq X] [Fintype X] (D : Finset X)
    (hD : D.card ≤ 16) (u : X → Fin 4) (good : (X → Fin 4) → Prop) [DecidablePred good]
    (hgood : ∀ c, (∀ x ∈ D, c x = u x) → good c) :
    Fintype.card (X → Fin 4) ≤ 4 ^ 16 * (univ.filter good).card := by
  classical
  let free : Finset X := univ \ D
  let choices (x : X) : Finset (Fin 4) := if x ∈ D then {u x} else univ
  let extns := Fintype.piFinset choices
  have hsub : extns ⊆ univ.filter good := by
    intro c hc
    apply mem_filter.mpr ⟨mem_univ _, hgood c ?_⟩
    intro x hx
    have := Fintype.mem_piFinset.mp hc x
    simpa [choices, hx] using this
  have hcard : extns.card = 4 ^ free.card := by
    rw [show extns = Fintype.piFinset choices from rfl, Fintype.card_piFinset]
    have hsize (x : X) : (choices x).card = if x ∈ D then 1 else 4 := by
      by_cases hx : x ∈ D <;> simp [choices, hx]
    simp_rw [hsize]
    rw [Finset.prod_ite]
    simp [free, sdiff_eq_filter]
  have split : free.card + D.card = Fintype.card X := by
    simpa [free] using card_sdiff_add_card_eq_card (subset_univ D)
  calc
    Fintype.card (X → Fin 4) = 4 ^ (free.card + D.card) := by simp [split]
    _ = 4 ^ D.card * extns.card := by rw [pow_add, hcard, Nat.mul_comm]
    _ ≤ 4 ^ 16 * (univ.filter good).card :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hD) (card_le_card hsub)

/-- The average over all colorings is at least the reciprocal of the extension loss. -/
private theorem many_lines {X Y : Type*} [Fintype X] [Nonempty X] (A : Finset Y)
    (good : Y → X → Prop) {K : ℕ}
    (h : ∀ L ∈ A, Fintype.card X ≤ K * (univ.filter (good L)).card) :
    ∃ c : X, A.card ≤ K * (A.filter (fun L => good L c)).card := by
  classical
  let kept (c : X) := (A.filter (fun L => good L c)).card
  obtain ⟨c, _, hc⟩ := exists_max_image (univ : Finset X) kept univ_nonempty
  refine ⟨c, ?_⟩
  have swap : (∑ L ∈ A, (univ.filter (good L)).card) = ∑ b : X, kept b :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow good
  have total : Fintype.card X * A.card ≤ Fintype.card X * (K * kept c) := calc
    _ = ∑ _L ∈ A, Fintype.card X := by simp [Nat.mul_comm]
    _ ≤ ∑ L ∈ A, K * (univ.filter (good L)).card := sum_le_sum h
    _ = K * ∑ b : X, kept b := by rw [← Finset.mul_sum, swap]
    _ ≤ K * ∑ _b : X, kept c :=
      Nat.mul_le_mul_left _ (sum_le_sum (fun b hb => hc b hb))
    _ = _ := by simp [Nat.mul_left_comm]
  exact Nat.le_of_mul_le_mul_left total Fintype.card_pos

private noncomputable def block {B : Finset ℝ²} (c : B → Fin 4) (i : Fin 4) : Finset ℝ² :=
  B.filter (fun a => ∃ ha : a ∈ B, c ⟨a, ha⟩ = i)

private theorem mem_block {B : Finset ℝ²} {c : B → Fin 4} {a : ℝ²} (ha : a ∈ B)
    {i : Fin 4} : a ∈ block c i ↔ c ⟨a, ha⟩ = i := by
  simp [block, ha]


private def separates (U : Finset ℝ²) (W : ℝ² → Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    {B : Finset ℝ²} (c : B → Fin 4) : Prop :=
  ∀ i, ∃ p ∈ U, p ∈ L ∧ W p ⊆ block c i

private theorem count_line (U B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (hw : ∀ p ∈ U, W p ⊆ B ∧ (W p).card ≤ 4) (L : AffineSubspace ℝ ℝ²)
    (hfour : (U.filter (fun p => p ∈ L)).card = 4)
    (hdis : ∀ p ∈ U, ∀ q ∈ U, p ∈ L → q ∈ L → p ≠ q → Disjoint (W p) (W q)) :
    Fintype.card (B → Fin 4) ≤ 4 ^ 16 * (univ.filter (separates U W L (B := B))).card := by
  classical
  let X := U.filter (fun p => p ∈ L)
  have hx : X.card = 4 := hfour
  let label : X ≃ Fin 4 := Finset.equivFinOfCardEq hx
  have facts (p : X) : (p : ℝ²) ∈ U ∧ (p : ℝ²) ∈ L := mem_filter.mp p.property
  let D : Finset B := univ.filter (fun a : B => (a : ℝ²) ∈ X.biUnion W)
  have hsmall : D.card ≤ 16 := calc
    D.card = (D.image (fun a : B => (a : ℝ²))).card :=
      (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (X.biUnion W).card := card_le_card (by
      rintro _ h
      obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp ha).2)
    _ ≤ X.card * 4 := card_biUnion_le_card_mul _ _ _ (fun p hp =>
      (hw p (mem_filter.mp hp).1).2)
    _ = 16 := by rw [hx]
  let u (a : B) : Fin 4 := if h : ∃ p : X, (a : ℝ²) ∈ W p then label h.choose else 0
  have prescribed (p : X) (a : B) (ha : (a : ℝ²) ∈ W p) : u a = label p := by
    have h : ∃ q : X, (a : ℝ²) ∈ W q := ⟨p, ha⟩
    simp only [u, dif_pos h]
    congr 1
    by_contra ne
    have dis := hdis _ (facts h.choose).1 _ (facts p).1 (facts h.choose).2 (facts p).2
      (fun eq => ne (Subtype.ext eq))
    exact Finset.disjoint_left.mp dis h.choose_spec ha
  refine count_extensions D hsmall u (separates U W L) ?_
  intro c hc
  have monochrome (p : X) {a : ℝ²} (ha : a ∈ W p) :
      a ∈ block c (label p) := by
    have hb := (hw _ (facts p).1).1 ha
    apply (mem_block hb).2
    have hd : (⟨a, hb⟩ : B) ∈ D :=
      mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨p, p.property, ha⟩⟩
    exact (hc _ hd).trans (prescribed p _ ha)
  intro i
  let q : X := label.symm i

  refine ⟨q, (facts q).1, (facts q).2, fun a ha => ?_⟩
  simpa [q] using monochrome q ha

end LoadedAnchorColoring

open LoadedAnchorColoring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3.H2 := by
  classical
  intro T U A S D hA hsize hload
  let through (p a : ℝ²) := (U.filter (fun q => a ∈ S q)).image (fun q => line[ℝ, p, q])
  let spoil (p : ℝ²) := (S p).biUnion (through p)
  let bad := U.biUnion spoil
  have hbad : bad.card ≤ 4 * D * U.card := by
    rw [Nat.mul_comm (4 * D)]
    apply card_biUnion_le_card_mul
    intro p hp
    calc
      (spoil p).card ≤ (S p).card * D := card_biUnion_le_card_mul _ _ _ (fun a _ =>
        card_image_le.trans (hload a))
      _ ≤ 4 * D := Nat.mul_le_mul_right _ (hsize p hp)
  let G := A \ bad
  let B := U.biUnion S
  have hB (p) (hp : p ∈ U) : S p ⊆ B := fun _ ha => mem_biUnion.mpr ⟨p,hp,ha⟩
  obtain ⟨c, hc⟩ := many_lines G (fun L => separates U S L (B := B)) (K := 4 ^ 16) (by
    intro L hL
    obtain ⟨hLA, hclean⟩ := mem_sdiff.mp hL
    apply count_line U B S (fun p hp => ⟨hB p hp, hsize p hp⟩) L (hA L hLA).2
    intro p hp q hq hpL hqL hpq
    apply disjoint_left.mpr
    intro a hap haq
    have heq : line[ℝ, p, q] = L := by
      obtain ⟨⟨x, _, y, _, _, he⟩, _⟩ := (hA L hLA).1
      subst L
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq
    exact hclean (mem_biUnion.mpr ⟨p, hp, mem_biUnion.mpr ⟨a, hap,
      mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, haq⟩, heq⟩⟩⟩))
  let F := G.filter (fun L => separates U S L c)
  refine ⟨fun a => if h : a ∈ B then c ⟨a,h⟩ else 0, F,
    (filter_subset _ _).trans sdiff_subset, ?_, ?_⟩
  · have split := card_sdiff_add_card_inter A bad
    have bound := card_le_card (inter_subset_right (s₁ := A) (s₂ := bad))
    change G.card ≤ 4 ^ 16 * F.card at hc
    change (A \ bad).card ≤ _ at hc
    omega
  · intro L hL i
    obtain ⟨p,hp,hpL,hs⟩ := (mem_filter.mp hL).2 i
    refine ⟨p,hp,hpL,fun a ha => ?_⟩
    simpa [hB p hp ha] using (mem_block (hB p hp ha)).mp (hs ha)
