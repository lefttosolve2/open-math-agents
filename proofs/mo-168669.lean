import OMAStatements.S_mo_168669
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_168669.main := by
  have hpos : OMA.S_mo_168669.pos
      = Set.range (fun t : ℝ => ((Real.sqrt (1 + t ^ 2), t) : ℝ × ℝ)) := by
    ext p
    simp only [OMA.S_mo_168669.pos, Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨p.2, ?_⟩
      have h3 : (1 : ℝ) + p.2 ^ 2 = p.1 ^ 2 := by linarith
      apply Prod.ext
      · show Real.sqrt (1 + p.2 ^ 2) = p.1
        rw [h3, Real.sqrt_sq h2.le]
      · rfl
    · rintro ⟨t, rfl⟩
      refine ⟨?_, Real.sqrt_pos.mpr (by positivity)⟩
      show (Real.sqrt (1 + t ^ 2)) ^ 2 - t ^ 2 = 1
      rw [Real.sq_sqrt (by positivity)]
      ring
  have hneg : OMA.S_mo_168669.neg
      = Set.range (fun t : ℝ => ((-Real.sqrt (1 + t ^ 2), t) : ℝ × ℝ)) := by
    ext p
    simp only [OMA.S_mo_168669.neg, Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨p.2, ?_⟩
      have h3 : (1 : ℝ) + p.2 ^ 2 = (-p.1) ^ 2 := by
        have h4 : (-p.1) ^ 2 = p.1 ^ 2 := by ring
        linarith
      apply Prod.ext
      · show -Real.sqrt (1 + p.2 ^ 2) = p.1
        rw [h3, Real.sqrt_sq (by linarith)]
        ring
      · rfl
    · rintro ⟨t, rfl⟩
      refine ⟨?_, ?_⟩
      · show (-Real.sqrt (1 + t ^ 2)) ^ 2 - t ^ 2 = 1
        rw [neg_sq, Real.sq_sqrt (by positivity)]
        ring
      · show -Real.sqrt (1 + t ^ 2) < 0
        have h5 : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
        linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpos]
    exact isConnected_range (by fun_prop)
  · rw [hneg]
    exact isConnected_range (by fun_prop)
  · refine Set.disjoint_left.mpr (fun p hp hn => ?_)
    have h1 : 0 < p.1 := hp.2
    have h2 : p.1 < 0 := hn.2
    linarith
  · ext p
    simp only [Set.mem_union, Set.mem_setOf_eq, OMA.S_mo_168669.pos, OMA.S_mo_168669.neg]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases lt_trichotomy p.1 0 with h0 | h0 | h0
      · right
        exact ⟨h, h0⟩
      · exfalso
        rw [h0] at h
        nlinarith [sq_nonneg p.2]
      · left
        exact ⟨h, h0⟩
