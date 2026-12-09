import OMAStatements.S_mo_483862
import Mathlib
open OMA.S_mo_483862

private lemma cmul (L : ℝ →ₗ[ℚ] ℝ) (x y : ℝ) :
    candidate L (x*y) = candidate L x * candidate L y := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [candidate, hx, hy, Real.log_mul, Real.exp_add]

theorem OMA.solution : type_of% @OMA.S_mo_483862.main := by
  intro N
  constructor
  · rintro ⟨hz,hp,hm,hu,hq⟩
    have ho : N 1 = 1 := by simpa using hq 1 (by decide)
    have hn : N (-1) = 1 := by simpa using hq (-1) (by decide)
    have hab (x : ℝ) : N |x| = N x := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, ← neg_one_mul, hm, hn, one_mul]
    let A : ℝ →+ ℝ :=
      { toFun := fun x => Real.log (N (Real.exp x))
        map_zero' := by simp [ho]
        map_add' := fun x y => by
          rw [Real.exp_add, hm, Real.log_mul (hp _ (Real.exp_ne_zero _)).ne'
            (hp _ (Real.exp_ne_zero _)).ne'] }
    let L := A.toRatLinearMap
    have he (x : ℝ) (hx : x ≠ 0) : L (Real.log x) = Real.log (N x) := by
      change Real.log (N (Real.exp (Real.log x))) = _
      rw [Real.exp_log_eq_abs hx, hab]
    have eqn : N = candidate L := by
      funext x
      by_cases hx : x = 0 <;> simp [candidate, hx, hz, he, Real.exp_log, hp]
    refine ⟨L, ⟨?_, ?_, eqn⟩, ?_⟩
    · intro q h
      rw [he _ (by exact_mod_cast h), hq q h, Real.log_one]
    · intro t ht hs H
      rw [he _ ht, Real.log_nonpos_iff (hp _ ht).le] at H
      rw [he _ hs]
      apply Real.log_nonpos (hp _ hs).le
      simpa [ho, max_eq_left H] using hu 1 t
    · rintro M ⟨_,_,h⟩
      ext x
      simpa [candidate, Real.exp_ne_zero] using congrFun (h.symm.trans eqn) (Real.exp x)
  · rintro ⟨L,⟨hq,ht,rfl⟩,_⟩
    let n := candidate L
    have pos (x : ℝ) (hx : x ≠ 0) : 0 < n x := by
      simp [n, candidate, hx, Real.exp_pos]
    have bound (x y : ℝ) (h : n y ≤ n x) : n (x+y) ≤ n x := by
      by_cases hx : x = 0
      · simpa [hx] using h
      by_cases hy : y = 0
      · simp [hy]
      let t := y/x
      have ht0 : t ≠ 0 := div_ne_zero hy hx
      have e : x*t = y := by dsimp [t]; field_simp
      have k : n t ≤ 1 := by
        apply le_of_mul_le_mul_left _ (pos x hx)
        rwa [mul_one, ← cmul, e]
      have m : n (1+t) ≤ 1 := by
        by_cases hs : 1+t = 0
        · simp [n, candidate, hs]
        · simp only [n, candidate, if_neg ht0, Real.exp_le_one_iff] at k
          simpa [n, candidate, hs] using ht t ht0 hs k
      change candidate L (x+y) ≤ _
      rw [← show x*(1+t) = x+y by rw [mul_add, mul_one, e], cmul]
      simpa using mul_le_mul_of_nonneg_left m (pos x hx).le
    refine ⟨by simp [candidate], pos, cmul L, fun x y => ?_, fun q h => ?_⟩
    · change n (x+y) ≤ max (n x) (n y)
      rcases le_total (n x) (n y) with h | h
      · simpa [add_comm, max_eq_right h] using bound y x h
      · simpa [max_eq_left h] using bound x y h
    · simp [candidate, show (q : ℝ) ≠ 0 by exact_mod_cast h, hq q h]
