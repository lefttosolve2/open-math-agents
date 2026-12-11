import OMAStatements.S_mo_310981

open OMA.S_mo_310981

theorem OMA.solution : type_of% @OMA.S_mo_310981.main := by
  have hline_pq : ∀ (w : Point → ℝ) (p q o : Point) (t : ℝ),
      powerDistance w (line o (outerNormal p q) t) p -
        powerDistance w (line o (outerNormal p q) t) q =
      powerDistance w o p - powerDistance w o q := by
    intro w p q o t
    simp only [powerDistance, line, outerNormal]
    ring
  have hline_r : ∀ (w : Point → ℝ) (p q o r : Point) (t : ℝ),
      powerDistance w (line o (outerNormal p q) t) r -
        powerDistance w (line o (outerNormal p q) t) p =
      (powerDistance w o r - powerDistance w o p) + 2 * t * cross p q r := by
    intro w p q o r t
    simp only [powerDistance, line, outerNormal, cross]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w p q r hcross o
    have h2cross : 2 * cross p q r ≠ 0 := mul_ne_zero two_ne_zero hcross
    constructor
    · intro ho
      subst ho
      simp only [weightedCenter, powerDistance, sqNorm]
      constructor
      · field_simp [h2cross]
        simp only [cross]
        ring
      · field_simp [h2cross]
        simp only [cross]
        ring
    · rintro ⟨h1, h2⟩
      apply Prod.ext
      · simp only [weightedCenter]
        rw [eq_div_iff h2cross]
        simp only [powerDistance, sqNorm, cross] at h1 h2 ⊢
        linear_combination (r.2 - p.2) * h1 - (q.2 - p.2) * h2
      · simp only [weightedCenter]
        rw [eq_div_iff h2cross]
        simp only [powerDistance, sqNorm, cross] at h1 h2 ⊢
        linear_combination (q.1 - p.1) * h2 - (r.1 - p.1) * h1
  · intro P w p q o hpq ho hcross ⟨r₀, hr₀P, hr₀pos, hr₀eq⟩
    ext z
    constructor
    · intro hz
      have hD_pos : 0 < (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
        by_contra hle
        push Not at hle
        have h1 : q.1 - p.1 = 0 := by nlinarith
        have h2 : q.2 - p.2 = 0 := by nlinarith
        exact hpq (Prod.ext (by linarith) (by linarith))
      have hD_ne : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 ≠ 0 := ne_of_gt hD_pos
      let t : ℝ := ((z.1 - o.1) * (q.2 - p.2) + (z.2 - o.2) * (p.1 - q.1)) /
        ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2)
      have horth : (q.1 - p.1) * (z.1 - o.1) + (q.2 - p.2) * (z.2 - o.2) = 0 := by
        have hz1 := hz.1
        have ho1 := ho.1
        simp only [powerDistance] at hz1 ho1
        linarith
      have hline_eq : line o (outerNormal p q) t = z := by
        apply Prod.ext
        · simp only [line, outerNormal, t]
          field_simp [hD_ne]
          linear_combination -(q.1 - p.1) * horth
        · simp only [line, outerNormal, t]
          field_simp [hD_ne]
          linear_combination -(q.2 - p.2) * horth
      have ht_nonneg : 0 ≤ t := by
        have hzr₀ : powerDistance w z p ≤ powerDistance w z r₀ := hz.2 r₀ hr₀P
        rw [← hline_eq] at hzr₀
        have hid := hline_r w p q o r₀ t
        nlinarith
      exact ⟨t, ht_nonneg, hline_eq⟩
    · rintro ⟨t, ht, rfl⟩
      change 0 ≤ t at ht
      refine ⟨?_, ?_⟩
      · have hid := hline_pq w p q o t
        have ho1 := ho.1
        linarith
      · intro r hrP
        have hid := hline_r w p q o r t
        have hor := ho.2 r hrP
        have hcr := hcross r hrP
        nlinarith
  · intro P w p q o hall r hrP
    by_contra hlt
    push Not at hlt
    let t : ℝ := max 0 ((powerDistance w o r - powerDistance w o p) / (-(2 * cross p q r)) + 1)
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : (powerDistance w o r - powerDistance w o p) / (-(2 * cross p q r)) + 1 ≤ t :=
      le_max_right _ _
    have hmem := (hall t ht0).2 r hrP
    have hid := hline_r w p q o r t
    have hpos : 0 < -(2 * cross p q r) := by linarith
    have hmul : powerDistance w o r - powerDistance w o p + (-(2 * cross p q r)) ≤
        t * (-(2 * cross p q r)) := by
      have h1 := (mul_le_mul_iff_of_pos_right hpos).mpr ht1
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos)] at h1
      linarith
    linarith
  · intro o d l u hl1 hl2
    have hslab : ∀ (o' d' l' u' t : ℝ), l' ≤ u' →
        (t ∈ slab o' d' l' u' ↔ l' ≤ o' + t * d' ∧ o' + t * d' ≤ u') := by
      intro o' d' l' u' t hlu
      by_cases hd : d' = 0
      · subst hd
        simp [slab]
      · rcases lt_or_gt_of_ne hd with hneg | hpos
        · have hle : (u' - o') / d' ≤ (l' - o') / d' := by
            rw [div_le_iff_of_neg hneg, div_mul_cancel₀ _ (ne_of_lt hneg)]
            linarith
          simp only [slab, if_neg hd, Set.mem_Icc, min_eq_right hle, max_eq_left hle]
          rw [div_le_iff_of_neg hneg, le_div_iff_of_neg hneg]
          constructor <;> intro h <;> constructor <;> linarith
        · have hle : (l' - o') / d' ≤ (u' - o') / d' :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
          simp only [slab, if_neg hd, Set.mem_Icc, min_eq_left hle, max_eq_right hle]
          rw [div_le_iff₀ hpos, le_div_iff₀ hpos]
          constructor <;> intro h <;> constructor <;> linarith
    have hside : ∀ (o' d' l' u' t : ℝ),
        t ∈ sideTimes o' d' l' u' ↔ o' + t * d' = l' ∨ o' + t * d' = u' := by
      intro o' d' l' u' t
      by_cases hd : d' = 0
      · subst hd
        simp [sideTimes]
      · simp only [sideTimes, if_neg hd, Set.mem_ofPred_eq, eq_div_iff hd]
        constructor <;> rintro (h | h)
        · left; linarith
        · right; linarith
        · left; linarith
        · right; linarith
    constructor
    · intro t
      simp only [clipped, inBox, line, Set.mem_inter_iff, Set.mem_Ici,
        hslab o.1 d.1 l.1 u.1 t hl1, hslab o.2 d.2 l.2 u.2 t hl2]
      tauto
    · intro t
      simp only [boundaryTimes, clipped, onBoxBoundary, inBox, line,
        Set.mem_inter_iff, Set.mem_union, Set.mem_Ici,
        hslab o.1 d.1 l.1 u.1 t hl1, hslab o.2 d.2 l.2 u.2 t hl2,
        hside o.1 d.1 l.1 u.1 t, hside o.2 d.2 l.2 u.2 t]
      tauto
  · intro w m p r
    simp only [powerDistance, sqNorm]
    constructor <;> intro h <;> linarith
