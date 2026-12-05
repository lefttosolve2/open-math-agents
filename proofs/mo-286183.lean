import OMAStatements.S_mo_286183

open OMA.S_mo_286183

namespace OMA.P_mo_286183

noncomputable def f : Plane → ℝ := fun x => -(x.1 ^ 2 + x.2 ^ 2)

theorem f_contDiff : ContDiff ℝ 1 f := by
  unfold f; fun_prop

theorem f_conc : StrictConcaveOn ℝ Set.univ f := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨x1, x2⟩ - ⟨y1, y2⟩ - hxy a b ha hb hab
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hne : 0 < (x1 - y1) ^ 2 + (x2 - y2) ^ 2 := by
    rcases eq_or_ne x1 y1 with h | h
    · have h2 : x2 ≠ y2 := fun h' => hxy (by rw [h, h'])
      have := lt_of_le_of_ne (sq_nonneg (x2 - y2)) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr h2)))
      nlinarith [sq_nonneg (x1 - y1)]
    · have := lt_of_le_of_ne (sq_nonneg (x1 - y1)) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr h)))
      nlinarith [sq_nonneg (x2 - y2)]
  have hab' : 0 < a * (1 - a) := mul_pos ha hb
  simp only [f, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  nlinarith [mul_pos hab' hne]

end OMA.P_mo_286183

theorem OMA.solution : type_of% @OMA.S_mo_286183.main := by
  refine ⟨OMA.P_mo_286183.f, OMA.P_mo_286183.f, {(0, 0)}, (0, 0), OMA.P_mo_286183.f_contDiff,
    OMA.P_mo_286183.f_conc, OMA.P_mo_286183.f_contDiff, OMA.P_mo_286183.f_conc, ?_, rfl⟩
  rintro ⟨x1, x2⟩
  simp only [Set.mem_singleton_iff, forall_eq, better, OMA.P_mo_286183.f]
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp
  · rintro ⟨h1, -⟩
    have h3 : ¬ (-(x1 ^ 2 + x2 ^ 2) < 0) := fun h => h1 ⟨by simpa using h, by simpa using h⟩
    have hs : x1 ^ 2 + x2 ^ 2 ≤ 0 := by
      by_contra hc
      exact h3 (by linarith [not_le.mp hc])
    have e1 : x1 ^ 2 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2]
    have e2 : x2 ^ 2 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2]
    have a1 : x1 = 0 := by simpa using e1
    have a2 : x2 = 0 := by simpa using e2
    rw [a1, a2]
