import OMAStatements.S_mo_43552

open Polynomial OMA.S_mo_43552

theorem OMA.solution : type_of% @OMA.S_mo_43552.main := by
  classical
  intro R r hr hR p d ha ray
  have hn : quartic R r p d ≠ 0 := by
    intro h
    have h₄ := congrArg (fun f : ℝ[X] => f.coeff 4) h
    simp only [quartic, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at h₄
    norm_num at h₄
    exact (ne_of_gt ha) h₄
  ext t
  let q := atParam p d t
  let u := Real.sqrt (q.x^2 + q.y^2)
  have hu : u^2 = q.x^2 + q.y^2 := Real.sq_sqrt (by positivity)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hR0 : 0 < R := lt_trans hr hR
  have heval : (quartic R r p d).eval t =
      (dot q q + R^2-r^2)^2 - 4*R^2*(q.x^2+q.y^2) := by
    simp [quartic, dot, q, atParam]
    ring
  have hs : t ∈ (quartic R r p d).roots ↔ onTorus R r q := by
    rw [mem_roots hn]
    change (quartic R r p d).eval t = 0 ↔ (u-R)^2+q.z^2=r^2
    rw [heval, dot, ← pow_two q.x, ← pow_two q.y, ← hu]
    have hprod : 0 ≤ 2 * R * u := by positivity
    have hpos : 0 < R^2-r^2 := by nlinarith [sq_nonneg (R-r), mul_pos (sub_pos.mpr hR) (add_pos hR0 hr)]
    constructor
    · intro h
      have hsq : (u^2+q.z*q.z+R^2-r^2)^2 = (2*R*u)^2 := by nlinarith
      have heq := (sq_eq_sq₀ (by nlinarith [sq_nonneg u, sq_nonneg q.z]) hprod).mp hsq
      nlinarith
    · intro h
      have heq : u^2 + q.z*q.z + R^2-r^2 = 2*R*u := by nlinarith
      rw [heq]
      ring
  have hbound (hit : onTorus R r q) : mayHit R r p d := by
    change (u-R)^2 + q.z^2 = r^2 at hit
    have hz : |q.z| ≤ r := (abs_le).mpr ⟨by nlinarith [sq_nonneg (u-R)], by nlinarith [sq_nonneg (u-R)]⟩
    have hupper : u ≤ R+r := by nlinarith [sq_nonneg q.z, sq_nonneg (u-R-r)]
    have hball : dot q q ≤ (R+r)^2 := by
      dsimp [dot]
      nlinarith [mul_nonneg hR0.le (sub_nonneg.mpr hupper)]
    let a := dot d d
    let b := dot p d
    let D := b^2-a*(dot p p-(R+r)^2)
    have hex : dot q q = a*t^2+2*b*t+dot p p := by dsimp [q, a, b, dot, atParam]; ring
    have hD : (a*t+b)^2 ≤ D := by
      dsimp [D]
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr (hex ▸ hball))]
    have hnD : 0 ≤ D := (sq_nonneg _).trans hD
    have hsD : |a*t+b| ≤ Real.sqrt D := by
      have := Real.sq_sqrt hnD
      have := Real.sqrt_nonneg D
      nlinarith [sq_abs (a*t+b), abs_nonneg (a*t+b)]
    refine ⟨hnD, ?_⟩
    change |a*p.z-b*d.z| ≤ a*r + |d.z| * Real.sqrt D
    calc
      _ = |a*q.z - d.z*(a*t+b)| := by congr 1; dsimp [q, atParam]; ring
      _ ≤ |a*q.z| + |d.z*(a*t+b)| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul, abs_mul, abs_of_pos ha]; gcongr
  by_cases h : mayHit R r p d
  · simp only [hits, if_pos h, Set.mem_setOf_eq]
    exact and_congr_left' hs
  · simp only [hits, if_neg h, Set.mem_empty_iff_false, Set.mem_setOf_eq, false_iff]
    exact fun hh => h (hbound hh.1)
