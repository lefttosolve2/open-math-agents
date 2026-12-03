import OMAStatements.S_mo_235776

open OMA.S_mo_235776

private theorem length_squared (a b : Point) :
    edgeLength a b ^ 2 = (b.1 - a.1)^2 + (b.2 - a.2)^2 := by
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem quartet_eq (a b c d : Point) :
    quartet (edgeLength a b) (edgeLength a c) (edgeLength a d)
      (edgeLength b c) (edgeLength b d) (edgeLength c d) =
      4 * (side a b c * side a b d) := by
  simp only [quartet, length_squared, side]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_235776.main := by
  intro S a b ha hb hab
  simp only [quartet_eq]
  have sideLeft : side a b a = 0 := by simp [side]
  have sideRight : side a b b = 0 := by unfold side; ring
  constructor
  · rintro (h | h) c hc d hd _ _ _ _ _
    · exact mul_nonneg (by norm_num) (mul_nonneg (h c hc) (h d hd))
    · exact mul_nonneg (by norm_num) (mul_nonneg_of_nonpos_of_nonpos (h c hc) (h d hd))
  · intro h
    by_cases hall : ∀ x ∈ S, 0 ≤ side a b x
    · exact Or.inl hall
    · push_neg at hall
      obtain ⟨c, hc, hneg⟩ := hall
      right
      intro d hd
      by_contra! hpos
      have hca : c ≠ a := by intro he; rw [he, sideLeft] at hneg; linarith
      have hcb : c ≠ b := by intro he; rw [he, sideRight] at hneg; linarith
      have hda : d ≠ a := by intro he; rw [he, sideLeft] at hpos; linarith
      have hdb : d ≠ b := by intro he; rw [he, sideRight] at hpos; linarith
      have hcd : c ≠ d := by intro he; rw [he] at hneg; linarith
      have hprod := h c hc d hd hca hcb hda hdb hcd
      have hlt : 4 * (side a b c * side a b d) < 0 :=
        mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos hneg hpos)
      exact (not_lt_of_ge hprod) hlt
