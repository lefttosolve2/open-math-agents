import OMAStatements.S_mo_384866

open OMA.S_mo_384866

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384866.main) := by
  intro h
  have hw : Continuous (fun t : ℝ => (1/2 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * (t : ℂ))) := by
    fun_prop
  have hsq : ∀ t : ℝ, ((1/2 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * (t : ℂ))) ^ 2
      = (fun z : ℂ => z) (loop (1/4) t) := by
    intro t
    simp only [loop]
    rw [mul_pow, sq (Complex.exp _), ← Complex.exp_add]
    push_cast
    ring_nf
  have h0 : ((1/2 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * ((0:ℝ) : ℂ))) = 1/2 := by
    simp
  have h1 : ((1/2 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * ((1:ℝ) : ℂ))) = -1/2 := by
    simp only [Complex.ofReal_one, mul_one]
    rw [Complex.exp_pi_mul_I]
    ring
  have key := h (fun z : ℂ => z) differentiableOn_id
    (by
      intro z hz w
      have hz0 : z ≠ 0 := hz.1
      have hw2 : w.val ^ 2 = z := w.property
      intro h2
      have : w.val = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · norm_num at h
        · exact h
      apply hz0
      rw [← hw2, this]
      ring)
    (by
      intro z hz p T
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      by_cases hp : (p : ℤ) = 0
      · have hm : (T x : H0 (fun z : ℂ => z) z) ∈ hodge (fun z : ℂ => z) z ((p : ℤ) - 1) := (T x).property
        have hne : ((p : ℤ) - 1) ≠ 0 := by omega
        simp only [hodge, hne, if_false, Submodule.mem_bot] at hm
        exact hm
      · have hm : (x : H0 (fun z : ℂ => z) z) ∈ hodge (fun z : ℂ => z) z (p : ℤ) := x.property
        simp only [hodge, hp, if_false, Submodule.mem_bot] at hm
        have hx : x = 0 := Subtype.ext hm
        subst hx
        exact congrArg Subtype.val (map_zero T))
    (1/4) (by norm_num) (by norm_num) _ hw
    (fun t _ => hsq t)
    (fun x => if x.val = 1/2 then (1 : ℂ) else 0)
    (by rw [h0]; norm_num) (by rw [h1]; norm_num)
  simp only [h0, h1] at key
  norm_num at key
