import OMAStatements.S_mo_168669

-- Problem: cell decomposition of real homogeneous hypersurfaces (the hyperbola x^2 - y^2 = 1)
-- Upstream: formal-conjectures statements/mo-168669.lean:0 (declaration OMA.S_mo_168669.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Each branch is the image of the real line under y -> (+-sqrt (1 + y^2), y), hence connected; the
-- branches are separated by the sign of x, and x = 0 is impossible on the curve.

open OMA.S_mo_168669 in
theorem OMA.solution : type_of% @OMA.S_mo_168669.main := by
  have hpos : pos = (fun y : ℝ => (Real.sqrt (1 + y ^ 2), y)) '' Set.univ := by
    ext ⟨x, y⟩
    simp only [pos, Set.mem_setOf_eq, Set.image_univ, Set.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h, hx⟩
      refine ⟨y, ?_, rfl⟩
      rw [show 1 + y ^ 2 = x ^ 2 by linarith]
      exact Real.sqrt_sq hx.le
    · rintro ⟨y', h1, rfl⟩
      rw [← h1]
      exact ⟨by rw [Real.sq_sqrt (by positivity)]; ring, Real.sqrt_pos.mpr (by positivity)⟩
  have hneg : neg = (fun y : ℝ => (-Real.sqrt (1 + y ^ 2), y)) '' Set.univ := by
    ext ⟨x, y⟩
    simp only [neg, Set.mem_setOf_eq, Set.image_univ, Set.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h, hx⟩
      refine ⟨y, ?_, rfl⟩
      rw [show 1 + y ^ 2 = (-x) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
      ring
    · rintro ⟨y', h1, rfl⟩
      rw [← h1]
      refine ⟨by rw [neg_sq, Real.sq_sqrt (by positivity)]; ring, ?_⟩
      have : 0 < Real.sqrt (1 + y' ^ 2) := Real.sqrt_pos.mpr (by positivity)
      linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpos]
    exact isConnected_univ.image _ (by fun_prop : Continuous fun y : ℝ =>
      (Real.sqrt (1 + y ^ 2), y)).continuousOn
  · rw [hneg]
    exact isConnected_univ.image _ (by fun_prop : Continuous fun y : ℝ =>
      (-Real.sqrt (1 + y ^ 2), y)).continuousOn
  · refine Set.disjoint_left.mpr fun p hp hn => ?_
    have h1 : 0 < p.1 := hp.2
    have h2 : p.1 < 0 := hn.2
    linarith
  · ext p
    simp only [pos, neg, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy p.1 0 with h0 | h0 | h0
      · exact Or.inr ⟨h, h0⟩
      · exfalso
        rw [h0] at h
        nlinarith [sq_nonneg p.2]
      · exact Or.inl ⟨h, h0⟩
