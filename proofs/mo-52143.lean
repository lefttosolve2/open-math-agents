import OMAStatements.S_mo_52143

theorem OMA.solution : type_of% @OMA.S_mo_52143.main := by
  intro a b c ha hb u
  have hab : a+b ≠ 0 := (add_pos ha hb).ne'
  have hp (x y : ℝ) : HasDerivAt (fun t : ℝ => c*(t^2+y^2-1)/(2*(a+b))) (c*x/(a+b)) x := by
    have h := ((((hasDerivAt_id x).fun_pow 2).add_const (y^2)).sub_const 1).const_mul c
    have h' := h.div_const (2*(a+b))
    have he : c * (2*x^(2-1)*1) / (2*(a+b)) = c*x/(a+b) := by field_simp <;> ring
    simpa only [id_eq, Nat.cast_ofNat, he] using h'
  constructor
  · intro x y
    refine ⟨hp x y, ?_⟩
    have he : (fun t => u x t) = fun t => c*(t^2+x^2-1)/(2*(a+b)) := by
      funext t
      simp only [u, add_comm (x^2)]
    rw [he]
    exact hp y x
  · constructor
    · intro x y
      have he : a*(c/(a+b)) + b*(c/(a+b)) = c := by field_simp <;> ring
      have hlin (t : ℝ) : HasDerivAt (fun z : ℝ => c*z/(a+b)) (c/(a+b)) t := by
        simpa using ((hasDerivAt_id t).const_mul c).div_const (a+b)
      exact ⟨he, hlin x, hlin y⟩
    · intro x y h
      simp [u, h]
