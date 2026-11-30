import OMAStatements.S_mo_375339

open OMA.S_mo_375339 in
theorem OMA.solution : type_of% @OMA.S_mo_375339.main := by
  refine ⟨?_, ?_⟩
  · intro a b c d e f hdet
    constructor
    · intro himg
      have key : ∀ x : ℝ, c * x + d * x ^ 2 + f = (a * x + b * x ^ 2 + e) ^ 2 := by
        intro x
        have hmem : aff a b c d e f (x, x ^ 2) ∈ P := by
          rw [← himg]; exact ⟨(x, x ^ 2), rfl, rfl⟩
        simpa [aff, P] using hmem
      have e0 := key 0
      have e1 := key 1
      have em1 := key (-1)
      have e2 := key 2
      have em2 := key (-2)
      have hb2 : b ^ 2 = 0 := by
        linear_combination (-1 / 24 : ℝ) * (e2 - 4 * e1 + 6 * e0 - 4 * em1 + em2)
      have hb : b = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hb2
      subst hb
      have hf : f = e ^ 2 := by linear_combination e0
      have hc : c = 2 * a * e := by linear_combination (1 / 2 : ℝ) * (e1 - em1)
      have hd : d = a ^ 2 := by linear_combination (1 / 2 : ℝ) * (e1 + em1) - e0
      have ha : a ≠ 0 := by
        intro h; apply hdet; rw [h]; ring
      refine ⟨a, e, ha, ?_⟩
      funext p
      simp only [aff, tau, hf, hc, hd]
      ext <;> ring
    · rintro ⟨s, t, hs, heq⟩
      rw [heq]
      ext ⟨x, y⟩
      constructor
      · rintro ⟨⟨u, v⟩, hv, hxy⟩
        simp only [P, Set.mem_setOf_eq] at hv
        simp only [tau, Prod.mk.injEq] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        simp only [P, Set.mem_setOf_eq]
        rw [hv]; ring
      · intro hy
        simp only [P, Set.mem_setOf_eq] at hy
        refine ⟨((x - t) / s, ((x - t) / s) ^ 2), rfl, ?_⟩
        simp only [tau, Prod.mk.injEq]
        constructor
        · field_simp; ring
        · rw [hy]; field_simp; ring
  · intro s t s' t'
    funext p
    simp only [tau, Function.comp]
    ext <;> ring
