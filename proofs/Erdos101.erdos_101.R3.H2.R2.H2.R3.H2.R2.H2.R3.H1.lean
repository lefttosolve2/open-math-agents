import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R3.H1
-- Credit: @Lexovian

open EuclideanGeometry

open Classical in
private lemma four_pts {T : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (T : Set (EuclideanSpace ℝ (Fin 2)))) :
    (T.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((T.filter (fun p => p ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) = (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ T := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_eq_of_mem {T : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (T : Set (EuclideanSpace ℝ (Fin 2))))
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) :
    line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma coord_eq_on_span (i : Fin 2) {p q x : EuclideanSpace ℝ (Fin 2)}
    (hpq_i : p i = q i) (hx : x ∈ line[ℝ, p, q]) : x i = p i := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  rw [AffineMap.lineMap_apply_module]
  simp [hpq_i]
  ring

private lemma mem_span_of_coord_eq (i : Fin 2) {p q y : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hpq_i : p i = q i) (hy_i : y i = p i) :
    y ∈ line[ℝ, p, q] := by
  have hex : ∃ j : Fin 2, p j ≠ q j := by
    by_contra hall
    apply hpq
    ext k
    exact Classical.not_not.mp (fun hne => hall ⟨k, hne⟩)
  obtain ⟨j, hj⟩ := hex
  have hji : j ≠ i := fun h => hj (h ▸ hpq_i)
  have hd : q j - p j ≠ 0 := sub_ne_zero.mpr hj.symm
  let t : ℝ := (y j - p j) / (q j - p j)
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  ext k
  have hk_or : k = i ∨ k = j := by
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all
  rcases hk_or with rfl | rfl
  · simp [hpq_i, hy_i]
    ring
  · simp [t]
    field_simp [hd]
    ring

open Classical in
private lemma axis_bound (i : Fin 2) (T : Finset (EuclideanSpace ℝ (Fin 2)))
    (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set (EuclideanSpace ℝ (Fin 2)))) :
    4 * (A.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p i = q i)).card ≤ T.card := by
  let Ai := A.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p i = q i)
  let fib := fun L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) => T.filter (fun x => x ∈ L)
  have hdisj : (Ai : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint fib := by
    intro L₁ hL₁ L₂ hL₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨hL₁A, p₁, _, q₁, _, hp₁L, hq₁L, hpq₁, hi₁⟩ := Finset.mem_filter.mp hL₁
    obtain ⟨hL₂A, p₂, _, q₂, _, hp₂L, hq₂L, hpq₂, hi₂⟩ := Finset.mem_filter.mp hL₂
    have hxL₁ : x ∈ L₁ := (Finset.mem_filter.mp hx₁).2
    have hxL₂ : x ∈ L₂ := (Finset.mem_filter.mp hx₂).2
    have hspan₁ : line[ℝ, p₁, q₁] = L₁ := line_eq_of_mem (hA L₁ hL₁A) hp₁L hq₁L hpq₁
    have hspan₂ : line[ℝ, p₂, q₂] = L₂ := line_eq_of_mem (hA L₂ hL₂A) hp₂L hq₂L hpq₂
    have hxi₁ : x i = p₁ i := coord_eq_on_span i hi₁ (hspan₁.symm ▸ hxL₁)
    have hxi₂ : x i = p₂ i := coord_eq_on_span i hi₂ (hspan₂.symm ▸ hxL₂)
    have hex_z : ∃ z : EuclideanSpace ℝ (Fin 2), z ∈ L₁ ∧ z ≠ x := by
      by_cases hpx : p₁ = x
      · exact ⟨q₁, hq₁L, fun hqx => hpq₁ (hpx.trans hqx.symm)⟩
      · exact ⟨p₁, hp₁L, hpx⟩
    obtain ⟨z, hzL₁, hzx⟩ := hex_z
    have hzi : z i = p₂ i := by
      have hz₁ : z i = p₁ i := coord_eq_on_span i hi₁ (hspan₁.symm ▸ hzL₁)
      linarith
    have hzL₂ : z ∈ L₂ := hspan₂ ▸ mem_span_of_coord_eq i hpq₂ hi₂ hzi
    have heq₁ : line[ℝ, x, z] = L₁ := line_eq_of_mem (hA L₁ hL₁A) hxL₁ hzL₁ hzx.symm
    have heq₂ : line[ℝ, x, z] = L₂ := line_eq_of_mem (hA L₂ hL₂A) hxL₂ hzL₂ hzx.symm
    exact hne (heq₁.symm.trans heq₂)
  have hsub : Ai.biUnion fib ⊆ T := by
    intro x hx
    obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxL).1
  have hsum : ∑ L ∈ Ai, (fib L).card = 4 * Ai.card := by
    have h4 : ∀ L ∈ Ai, (fib L).card = 4 := fun L hL => four_pts (hA L (Finset.mem_filter.mp hL).1)
    rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]
  calc 4 * Ai.card = ∑ L ∈ Ai, (fib L).card := hsum.symm
    _ = (Ai.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ T.card := Finset.card_le_card hsub

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3.H1 := by
  intro T A hA
  exact ⟨axis_bound 0 T A hA, axis_bound 1 T A hA⟩
