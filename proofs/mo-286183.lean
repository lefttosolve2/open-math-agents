import OMAStatements.S_mo_286183

namespace OMA.P_mo_286183

open OMA.S_mo_286183

theorem solution : type_of% @OMA.S_mo_286183.main := by
  let u : Plane → ℝ := fun q => -(q.1 ^ 2 + q.2 ^ 2)
  have hcd : ContDiff ℝ 1 u := by
    have h1 : ContDiff ℝ 1 (fun q : Plane => q.1 ^ 2) := (contDiff_fst).pow 2
    have h2 : ContDiff ℝ 1 (fun q : Plane => q.2 ^ 2) := (contDiff_snd).pow 2
    exact (h1.add h2).neg
  have hsc : StrictConcaveOn ℝ Set.univ u := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ hxy a b ha hb hab
    simp only [u, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    have hdiff : (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 > 0 := by
      have hne : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
        by_contra h
        push Not at h
        exact hxy (Prod.ext h.1 h.2)
      rcases hne with h1 | h2
      · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h1), sq_nonneg (x.2 - y.2)]
      · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h2), sq_nonneg (x.1 - y.1)]
    have hid : -(a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2)) +
        ((a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2) =
        -(a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)) := by
      have ha' : a = 1 - b := by linarith
      rw [ha']
      ring
    have hab_pos : 0 < a * b := mul_pos ha hb
    nlinarith [mul_pos hab_pos hdiff]
  refine ⟨u, u, {(0, 0)}, (0, 0), hcd, hsc, hcd, hsc, ?_, rfl⟩
  intro x
  simp only [Set.mem_singleton_iff, forall_eq, better, u,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, neg_zero, and_self]
  constructor
  · rintro rfl
    simp
  · rintro ⟨h1, _⟩
    have hle : 0 ≤ x.1 ^ 2 + x.2 ^ 2 := by positivity
    have hge : x.1 ^ 2 + x.2 ^ 2 ≤ 0 := by linarith
    have hsum : x.1 ^ 2 + x.2 ^ 2 = 0 := le_antisymm hge hle
    have hx1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    have hx2 : x.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    exact Prod.ext hx1 hx2

end OMA.P_mo_286183

theorem OMA.solution : type_of% @OMA.S_mo_286183.main :=
  OMA.P_mo_286183.solution
