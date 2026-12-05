import OMAStatements.S_mo_316184
import Mathlib

/-!
Parts one and two are direct. For part three take lo = minus then pluses and hi = plus then
minuses, both of length height + 1 (so not old). An old expansion strictly between them must
have length zero: a first sign plus contradicts s < hi, a first sign minus contradicts lo < s,
since beyond position 0 the bounds take the extreme digits and beyond height they vanish.
-/

theorem OMA.solution : type_of% @OMA.S_mo_316184.main := by
  intro old height hpos hlen hord
  have hbound : ∀ t i, -1 ≤ OMA.S_mo_316184.digit t i ∧ OMA.S_mo_316184.digit t i ≤ 1 := by
    intro t i
    unfold OMA.S_mo_316184.digit
    split_ifs <;> norm_num
  have hnz : ∀ t i, OMA.S_mo_316184.digit t i ≠ 0 → i < t.length := by
    intro t i h
    by_contra hc
    unfold OMA.S_mo_316184.digit at h
    rw [dif_neg hc] at h
    exact h rfl
  have hsucc : height < height + 1 := Order.lt_add_one_iff.2 le_rfl
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    refine ⟨a, fun j hj => ?_, ?_⟩
    · simp [OMA.S_mo_316184.digit, OMA.S_mo_316184.ordinalExpansion, hj, hj.trans ha]
    · simp [OMA.S_mo_316184.digit, OMA.S_mo_316184.ordinalExpansion, ha]
  · intro h
    exact lt_irrefl height (hlen _ h)
  · classical
    obtain ⟨lo, hlol, hlo⟩ : ∃ lo : OMA.S_mo_316184.SignExpansion, lo.length = height + 1 ∧
        ∀ i, OMA.S_mo_316184.digit lo i =
          if i < height + 1 then (if i = 0 then -1 else 1) else 0 := by
      refine ⟨⟨height + 1, fun i => decide (i.1 ≠ 0)⟩, rfl, fun i => ?_⟩
      by_cases h : i < height + 1 <;> by_cases h0 : i = 0 <;> simp [OMA.S_mo_316184.digit, h, h0]
    obtain ⟨hi, hhil, hhi⟩ : ∃ hi : OMA.S_mo_316184.SignExpansion, hi.length = height + 1 ∧
        ∀ i, OMA.S_mo_316184.digit hi i =
          if i < height + 1 then (if i = 0 then 1 else -1) else 0 := by
      refine ⟨⟨height + 1, fun i => decide (i.1 = 0)⟩, rfl, fun i => ?_⟩
      by_cases h : i < height + 1 <;> by_cases h0 : i = 0 <;> simp [OMA.S_mo_316184.digit, h, h0]
    have h01 : (0 : Ordinal) < height + 1 := hpos.trans hsucc
    have hz0 : OMA.S_mo_316184.digit OMA.S_mo_316184.zeroExpansion 0 = 0 := by
      simp [OMA.S_mo_316184.digit, OMA.S_mo_316184.zeroExpansion]
    have hlz : OMA.S_mo_316184.SignLT lo OMA.S_mo_316184.zeroExpansion := by
      refine ⟨0, fun j hj => absurd hj (not_lt.2 zero_le), ?_⟩
      rw [hlo, hz0, if_pos h01, if_pos rfl]
      norm_num
    have hzh : OMA.S_mo_316184.SignLT OMA.S_mo_316184.zeroExpansion hi := by
      refine ⟨0, fun j hj => absurd hj (not_lt.2 zero_le), ?_⟩
      rw [hhi, hz0, if_pos h01, if_pos rfl]
      norm_num
    refine ⟨lo, hi, fun h => ?_, fun h => ?_, hlz, hzh, ?_⟩
    · have := hlen _ h
      rw [hlol] at this
      exact lt_irrefl _ (hsucc.trans this)
    · have := hlen _ h
      rw [hhil] at this
      exact lt_irrefl _ (hsucc.trans this)
    · intro s hs
      constructor
      · rintro ⟨h1, h2⟩
        have hsl : ∀ i, OMA.S_mo_316184.digit s i ≠ 0 → i < height + 1 :=
          fun i h => ((hnz s i h).trans (hlen s hs)).trans hsucc
        by_cases hl : s.length = 0
        · obtain ⟨len, sg⟩ := s
          simp only at hl
          subst hl
          simp only [OMA.S_mo_316184.zeroExpansion, OMA.S_mo_316184.SignExpansion.mk.injEq,
            heq_eq_eq, true_and]
          funext i
          exact absurd i.2 (not_lt.2 zero_le)
        · have hl0 : 0 < s.length := pos_iff_ne_zero.2 hl
          have hd : OMA.S_mo_316184.digit s 0 = 1 ∨ OMA.S_mo_316184.digit s 0 = -1 := by
            unfold OMA.S_mo_316184.digit
            rw [dif_pos hl0]
            split_ifs <;> simp
          rcases hd with hd | hd
          · obtain ⟨i, -, hi'⟩ := h2
            rw [hhi] at hi'
            by_cases ha : i < height + 1
            · rw [if_pos ha] at hi'
              split_ifs at hi' with h0
              · subst h0
                rw [hd] at hi'
                exact absurd hi' (lt_irrefl _)
              · linarith [(hbound s i).1]
            · rw [if_neg ha] at hi'
              exact absurd (hsl i hi'.ne) ha
          · obtain ⟨i, -, hi'⟩ := h1
            rw [hlo] at hi'
            by_cases ha : i < height + 1
            · rw [if_pos ha] at hi'
              split_ifs at hi' with h0
              · subst h0
                rw [hd] at hi'
                exact absurd hi' (lt_irrefl _)
              · linarith [(hbound s i).2]
            · rw [if_neg ha] at hi'
              exact absurd (hsl i hi'.ne') ha
      · rintro rfl
        exact ⟨hlz, hzh⟩
