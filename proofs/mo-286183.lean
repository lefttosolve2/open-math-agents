import OMAStatements.S_mo_286183

theorem OMA.solution : type_of% @OMA.S_mo_286183.main := by
  let u : OMA.S_mo_286183.Plane → ℝ := fun p => -(p.1 ^ 2 + p.2 ^ 2)
  have hu_diff : ContDiff ℝ 1 u :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).neg
  have hu_conc : StrictConcaveOn ℝ Set.univ u := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    simp only [u, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    have hne : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
      by_cases h1 : x.1 = y.1
      · exact Or.inr fun h2 => hxy (Prod.ext h1 h2)
      · exact Or.inl h1
    have hsq_pos : 0 < (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
      rcases hne with h1 | h2
      · have : 0 < (x.1 - y.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
        positivity
      · have : 0 < (x.2 - y.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h2)
        positivity
    have hprod_pos : 0 < a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) :=
      mul_pos (mul_pos ha hb) hsq_pos
    have hid :
        -((a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2) -
          (a * -(x.1 ^ 2 + x.2 ^ 2) + b * -(y.1 ^ 2 + y.2 ^ 2)) =
        a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
      have ha' : a = 1 - b := by linarith
      rw [ha']
      ring
    linarith
  refine ⟨u, u, {(0, 0)}, (0, 0), hu_diff, hu_conc, hu_diff, hu_conc, ?_, rfl⟩
  intro x
  simp only [Set.mem_singleton_iff, forall_eq, OMA.S_mo_286183.better, and_self]
  constructor
  · rintro rfl
    simp [u]
  · rintro ⟨h1, _⟩
    dsimp [u] at h1
    have hle : x.1 ^ 2 + x.2 ^ 2 ≤ 0 := by linarith
    have hx1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    have hx2 : x.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    exact Prod.ext hx1 hx2
