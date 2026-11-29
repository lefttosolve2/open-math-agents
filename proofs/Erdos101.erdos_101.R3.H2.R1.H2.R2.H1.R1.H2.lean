import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1

/-!
# Proof of `Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R1.H2`

Every horizontal line determined by two points `a ≠ b` with `a 1 = b 1` has exact carrier
`{x : ℝ² | x 1 = r 1}` for any point `r` on the line. Consequently, any two horizontal
four-point lines sharing a point coincide, giving both the per-point cap (`≤ 1`) and the
disjoint-fiber global cap (`4 * |Ah| ≤ |S|`).
-/

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R1
-- Credit: @mjsechrest2

open EuclideanGeometry
open scoped Classical

private lemma mem_line_iff_y_eq_of_horiz {a b r : ℝ²} (hab : a ≠ b)
    (hr : r ∈ line[ℝ, a, b])
    {p q : ℝ²} (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b])
    (hpq : p ≠ q) (hpy : p 1 = q 1) :
    ∀ x : ℝ², x ∈ line[ℝ, a, b] ↔ x 1 = r 1 := by
  have hmem_form : ∀ u : ℝ², u ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, u = t • (b - a) + a := by
    intro u
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, by
        ext i
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, by
        ext i
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring⟩
  obtain ⟨tp, htp⟩ := (hmem_form p).mp hp
  obtain ⟨tq, htq⟩ := (hmem_form q).mp hq
  obtain ⟨tr, htr⟩ := (hmem_form r).mp hr
  have htne : tp ≠ tq := fun h => hpq (by rw [htp, htq, h])
  have hba1 : b 1 - a 1 = 0 := by
    have hp1 : p 1 = tp * (b 1 - a 1) + a 1 := by simp [htp]
    have hq1 : q 1 = tq * (b 1 - a 1) + a 1 := by simp [htq]
    have hmul : (tp - tq) * (b 1 - a 1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr htne)
  have hr1 : r 1 = a 1 := by
    have h1 : r 1 = tr * (b 1 - a 1) + a 1 := by simp [htr]
    rw [hba1, mul_zero, zero_add] at h1
    exact h1
  have hba0 : b 0 - a 0 ≠ 0 := by
    intro h0
    apply hab
    ext i
    fin_cases i
    · change a 0 = b 0; linarith
    · change a 1 = b 1; linarith
  intro x
  rw [hmem_form]
  constructor
  · rintro ⟨t, rfl⟩
    simp [hba1, hr1]
  · intro hx1
    refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i
    fin_cases i
    · change x 0 = (((x 0 - a 0) / (b 0 - a 0)) • (b - a) + a) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hba0]
      ring
    · change x 1 = (((x 0 - a 0) / (b 0 - a 0)) • (b - a) + a) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [hba1, mul_zero, zero_add, ← hr1, hx1]

private lemma horiz_line_eq_of_mem {S : Finset ℝ²} {L₁ L₂ : AffineSubspace ℝ ℝ²}
    (hL₁ : L₁ ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hL₂ : L₂ ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {r : ℝ²} (hr₁ : r ∈ L₁) (hr₂ : r ∈ L₂)
    (hh₁ : ∃ p ∈ S, ∃ q ∈ S, p ∈ L₁ ∧ q ∈ L₁ ∧ p ≠ q ∧ p 1 = q 1)
    (hh₂ : ∃ p ∈ S, ∃ q ∈ S, p ∈ L₂ ∧ q ∈ L₂ ∧ p ≠ q ∧ p 1 = q 1) :
    L₁ = L₂ := by
  obtain ⟨a₁, _, b₁, _, hab₁, rfl⟩ := hL₁.1
  obtain ⟨a₂, _, b₂, _, hab₂, rfl⟩ := hL₂.1
  obtain ⟨p₁, _, q₁, _, hp₁, hq₁, hpq₁, hpy₁⟩ := hh₁
  obtain ⟨p₂, _, q₂, _, hp₂, hq₂, hpq₂, hpy₂⟩ := hh₂
  have h1 := mem_line_iff_y_eq_of_horiz hab₁ hr₁ hp₁ hq₁ hpq₁ hpy₁
  have h2 := mem_line_iff_y_eq_of_horiz hab₂ hr₂ hp₂ hq₂ hpq₂ hpy₂
  ext x
  exact (h1 x).trans (h2 x).symm

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1.H2 := by
  intro S A hA
  let Ah := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  constructor
  · have hdisj : Set.PairwiseDisjoint (Ah : Set (AffineSubspace ℝ ℝ²))
        (fun L => S.filter (fun p => p ∈ L)) := by
      intro L₁ hL₁ L₂ hL₂ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      obtain ⟨hL₁A, hh₁⟩ := Finset.mem_filter.mp hL₁
      obtain ⟨hL₂A, hh₂⟩ := Finset.mem_filter.mp hL₂
      exact hne (horiz_line_eq_of_mem (hA L₁ hL₁A) (hA L₂ hL₂A)
        (Finset.mem_filter.mp hr₁).2 (Finset.mem_filter.mp hr₂).2 hh₁ hh₂)
    have hcard4 : ∀ L ∈ Ah, (S.filter (fun p => p ∈ L)).card = 4 := by
      intro L hL
      have hLA := (Finset.mem_filter.mp hL).1
      have hnc : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := (hA L hLA).2
      have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
          (L : Set ℝ²) ∩ (S : Set ℝ²) := by
        ext p; simp [and_comm]
      rw [← Set.ncard_coe_finset, hset, hnc]
    have hsub : Ah.biUnion (fun L => S.filter (fun p => p ∈ L)) ⊆ S := by
      intro p hp
      obtain ⟨L, _, hpL⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hpL).1
    have hbi := Finset.card_biUnion hdisj
    have hsum : ∑ L ∈ Ah, (S.filter (fun p => p ∈ L)).card = 4 * Ah.card := by
      rw [Finset.sum_congr rfl hcard4, Finset.sum_const, smul_eq_mul, mul_comm]
    calc 4 * Ah.card
        = (Ah.biUnion (fun L => S.filter (fun p => p ∈ L))).card := by rw [hbi, hsum]
      _ ≤ S.card := Finset.card_le_card hsub
  · intro r
    refine Finset.card_le_one.mpr fun L₁ hL₁ L₂ hL₂ => ?_
    obtain ⟨hL₁A, hr₁, hh₁⟩ := Finset.mem_filter.mp hL₁
    obtain ⟨hL₂A, hr₂, hh₂⟩ := Finset.mem_filter.mp hL₂
    exact horiz_line_eq_of_mem (hA L₁ hL₁A) (hA L₂ hL₂A) hr₁ hr₂ hh₁ hh₂
