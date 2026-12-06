import OMAStatements.S_mo_286183
import Mathlib

open OMA.S_mo_286183

/-- Take `u = v = -(x² + y²)`: two points are comparable exactly when their values differ, and
only the origin has value `0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_286183.main := by
  let u : Plane → ℝ := fun z => -(z.1 ^ 2 + z.2 ^ 2)
  have hu : ContDiff ℝ 1 u := by fun_prop
  have hsc : StrictConcaveOn ℝ Set.univ u := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hne : 0 < (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
      by_contra h
      apply hxy
      have h1 : (x.1 - y.1) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
      have h2 : (x.2 - y.2) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
      exact Prod.ext (by nlinarith [pow_eq_zero_iff (n := 2) (a := x.1 - y.1) two_ne_zero |>.mp h1])
        (by nlinarith [pow_eq_zero_iff (n := 2) (a := x.2 - y.2) two_ne_zero |>.mp h2])
    simp only [u, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    nlinarith [mul_pos ha hb, hne]
  have hu0 : ∀ x : Plane, u x = 0 ↔ x = 0 := by
    intro x
    constructor
    · intro h
      simp only [u, neg_eq_zero] at h
      have h1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
      have h2 : x.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
      exact Prod.ext h1 h2
    · rintro rfl; simp [u]
  refine ⟨u, u, {0}, 0, hu, hsc, hu, hsc, fun x => ?_, rfl⟩
  simp only [Set.mem_singleton_iff, forall_eq, better, and_self, not_lt]
  constructor
  · rintro rfl; exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨h1, h2⟩
    have : u x = u 0 := le_antisymm h2 h1
    rw [show u 0 = 0 by simp [u]] at this
    exact (hu0 x).mp this
