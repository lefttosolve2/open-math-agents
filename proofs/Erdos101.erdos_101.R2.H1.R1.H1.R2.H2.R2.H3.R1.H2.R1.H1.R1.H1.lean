import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1

-- Credit: @Oceanswave

/-!
Proof of `OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1.H1`.

The signed-area functional `side y b p = (p 0 - y 0) * (b 1 - y 1) - (p 1 - y 1) * (b 0 - y 0)` is
affine in `p` and vanishes at `y` and `b`. Evaluating it at `z = u • x + (1 - u) • y = v • a + (1 - v) • b`
gives `u * side y b x = v * side y b a`, so `side y b a = (u / v) * side y b x`. Distinctness of
`line[ℝ, x, y]` and `line[ℝ, a, b]` forces `side y b x ≠ 0` (and similarly `side Y B x ≠ 0`).
Dividing out these nonzero factors identifies the parallel/intersection condition `meeting x a y b Y B`
with `u / v = U / V`.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1.H1]
  intro x a y b Y B z Z u v U V hxy hxY hbz hBZ
    hzxy hzab hZxY hZaB hlines1 hlines2 hz1 hz2 hZ1 hZ2 hv hV
  let side (p0 p1 p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
    (p 0 - p0 0) * (p1 1 - p0 1) - (p 1 - p0 1) * (p1 0 - p0 0)
  change ((side y b x = side y b a ∧ side Y B x = side Y B a) ∨
      ∃ t : ℝ, side y b (t • x + (1 - t) • a) = 0 ∧
        side Y B (t • x + (1 - t) • a) = 0) ↔ u / v = U / V
  have h_aff : ∀ (p0 p1 p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      side p0 p1 (t • p + (1 - t) • q) = t * side p0 p1 p + (1 - t) * side p0 p1 q := by
    intro p0 p1 p q t
    dsimp only [side]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hline_eq : ∀ {p0 p1 p q : EuclideanSpace ℝ (Fin 2)},
      p ∈ line[ℝ, p0, p1] → q ∈ line[ℝ, p0, p1] → p ≠ q →
      line[ℝ, p, q] = line[ℝ, p0, p1] := by
    intro p0 p1 p q hp hq hpq
    have hcol : Collinear ℝ (line[ℝ, p0, p1] : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p0, p1 - p0, fun w hw => ?_⟩
      obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hw
      exact ⟨r, (AffineMap.lineMap_apply_module' p0 p1 r).trans (vadd_eq_add _ _).symm⟩
    have heq := hcol.affineSpan_eq_of_ne hp hq hpq
    rwa [AffineSubspace.affineSpan_coe] at heq
  have hwedge : ∀ (p0 p1 q0 q1 w : EuclideanSpace ℝ (Fin 2)) (r1 r2 : ℝ),
      p0 ≠ q0 → q1 ≠ w →
      w ∈ line[ℝ, p0, q0] → w ∈ line[ℝ, p1, q1] →
      line[ℝ, p0, q0] ≠ line[ℝ, p1, q1] →
      w = r1 • p0 + (1 - r1) • q0 → w = r2 • p1 + (1 - r2) • q1 →
      r2 ≠ 0 → side q0 q1 p0 ≠ 0 ∧ side q0 q1 p1 = (r1 / r2) * side q0 q1 p0 := by
    intro p0 p1 q0 q1 w r1 r2 hpq0 hq1w hw1 hw2 hne hwr1 hwr2 hr2
    have hq0 : side q0 q1 q0 = 0 := by dsimp only [side]; ring
    have hq1 : side q0 q1 q1 = 0 := by dsimp only [side]; ring
    have hs1 : side q0 q1 w = r1 * side q0 q1 p0 := by
      rw [hwr1, h_aff, hq0]; ring
    have hs2 : side q0 q1 w = r2 * side q0 q1 p1 := by
      rw [hwr2, h_aff, hq1]; ring
    have hratio : side q0 q1 p1 = (r1 / r2) * side q0 q1 p0 := by
      rw [div_mul_eq_mul_div, eq_div_iff hr2]
      linarith
    refine ⟨?_, hratio⟩
    intro hsz
    have hsa : side q0 q1 p1 = 0 := by rw [hratio, hsz, mul_zero]
    have hq10 : q1 ≠ q0 := by
      intro heq
      have hq0w : q0 ≠ w := heq ▸ hq1w
      have hl1 : line[ℝ, q0, w] = line[ℝ, p0, q0] :=
        hline_eq (right_mem_affineSpan_pair ℝ p0 q0) hw1 hq0w
      have hl2 : line[ℝ, q1, w] = line[ℝ, p1, q1] :=
        hline_eq (right_mem_affineSpan_pair ℝ p1 q1) hw2 hq1w
      have hl2' : line[ℝ, q0, w] = line[ℝ, p1, q1] := by
        conv_lhs => rw [← heq]
        exact hl2
      exact hne (hl1.symm.trans hl2')
    have hp1q1 : p1 ≠ q1 := by
      intro heq
      apply hq1w
      rw [hwr2, heq, ← add_smul, add_sub_cancel, one_smul]
    have hmem_of_side : ∀ p : EuclideanSpace ℝ (Fin 2),
        side q0 q1 p = 0 → p ∈ line[ℝ, q0, q1] := by
      intro p hp
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      by_cases h0 : q1 0 - q0 0 ≠ 0
      · refine ⟨(p 0 - q0 0) / (q1 0 - q0 0), ?_⟩
        rw [AffineMap.lineMap_apply_module']
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        dsimp only [side] at hp
        fin_cases i
        · change (p 0 - q0 0) / (q1 0 - q0 0) * (q1 0 - q0 0) + q0 0 = p 0
          rw [div_mul_cancel₀ _ h0]; ring
        · change (p 0 - q0 0) / (q1 0 - q0 0) * (q1 1 - q0 1) + q0 1 = p 1
          apply mul_right_cancel₀ h0
          rw [add_mul, mul_right_comm, div_mul_cancel₀ _ h0]
          linear_combination hp
      · have h0' : q1 0 = q0 0 := sub_eq_zero.mp (not_ne_iff.mp h0)
        have h1 : q1 1 - q0 1 ≠ 0 := by
          intro h1z
          apply hq10
          ext i
          fin_cases i
          · exact h0'
          · exact sub_eq_zero.mp h1z
        refine ⟨(p 1 - q0 1) / (q1 1 - q0 1), ?_⟩
        rw [AffineMap.lineMap_apply_module']
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        dsimp only [side] at hp
        fin_cases i
        · change (p 1 - q0 1) / (q1 1 - q0 1) * (q1 0 - q0 0) + q0 0 = p 0
          apply mul_right_cancel₀ h1
          rw [add_mul, mul_right_comm, div_mul_cancel₀ _ h1]
          linear_combination -hp
        · change (p 1 - q0 1) / (q1 1 - q0 1) * (q1 1 - q0 1) + q0 1 = p 1
          rw [div_mul_cancel₀ _ h1]; ring
    have hl1 : line[ℝ, p0, q0] = line[ℝ, q0, q1] :=
      hline_eq (hmem_of_side p0 hsz) (left_mem_affineSpan_pair ℝ q0 q1) hpq0
    have hl2 : line[ℝ, p1, q1] = line[ℝ, q0, q1] :=
      hline_eq (hmem_of_side p1 hsa) (right_mem_affineSpan_pair ℝ q0 q1) hp1q1
    exact hne (hl1.trans hl2.symm)
  obtain ⟨hs1, ha1⟩ := hwedge x a y b z u v hxy hbz hzxy hzab hlines1 hz1 hz2 hv
  obtain ⟨hs2, ha2⟩ := hwedge x a Y B Z U V hxY hBZ hZxY hZaB hlines2 hZ1 hZ2 hV
  constructor
  · rintro (⟨h1, h2⟩ | ⟨t, ht1, ht2⟩)
    · have hr1 : u / v = 1 :=
        mul_right_cancel₀ hs1 (by rw [one_mul]; exact ha1.symm.trans h1.symm)
      have hr2 : U / V = 1 :=
        mul_right_cancel₀ hs2 (by rw [one_mul]; exact ha2.symm.trans h2.symm)
      exact hr1.trans hr2.symm
    · rw [h_aff] at ht1 ht2
      have hk1 : t + (1 - t) * (u / v) = 0 :=
        (mul_eq_zero.mp (by linear_combination ht1 - (1 - t) * ha1)).resolve_right hs1
      have hk2 : t + (1 - t) * (U / V) = 0 :=
        (mul_eq_zero.mp (by linear_combination ht2 - (1 - t) * ha2)).resolve_right hs2
      have h1t : 1 - t ≠ 0 := by
        intro h
        have ht : t = 1 := by linarith
        rw [ht] at hk1
        norm_num at hk1
      have hdiff : (1 - t) * (u / v - U / V) = 0 := by linear_combination hk1 - hk2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h1t)
  · intro hr
    by_cases h1 : u / v = 1
    · left
      exact ⟨by rw [ha1, h1, one_mul], by rw [ha2, ← hr, h1, one_mul]⟩
    · right
      have hsub : u / v - 1 ≠ 0 := sub_ne_zero.mpr h1
      have hq : (u / v) / (u / v - 1) * (u / v - 1) = u / v := div_mul_cancel₀ _ hsub
      have h0 : (u / v) / (u / v - 1) + (1 - (u / v) / (u / v - 1)) * (u / v) = 0 :=
        mul_right_cancel₀ hsub (by linear_combination (1 - u / v) * hq)
      refine ⟨(u / v) / (u / v - 1), ?_, ?_⟩
      · rw [h_aff, ha1]
        linear_combination h0 * side y b x
      · rw [h_aff, ha2, ← hr]
        linear_combination h0 * side Y B x
