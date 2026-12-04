import OMAStatements.S_mo_323422

theorem OMA.solution : type_of% @OMA.S_mo_323422.main := by
  intro g b hb hg
  have h1b : 0 < 1 + 2 * b := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    unfold OMA.S_mo_323422.sol
    have hle : 1 + 2 * b ≤ (1 + 2 * b) * Real.exp (2 * t) := by
      have hexp : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
      nlinarith
    rw [if_pos hle, div_self (ne_of_gt h1b), Real.log_one, zero_div, add_zero, one_mul]
  · intro x hx hxb
    unfold OMA.S_mo_323422.sol
    have hlt : (1 + 2 * x) * Real.exp (2 * 0) < 1 + 2 * b := by
      rw [mul_zero, Real.exp_zero, mul_one]; linarith
    rw [if_neg (not_le_of_gt hlt)]
  · intro t x ht hx hxb hne
    have h1x : 0 < 1 + 2 * x := by linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hEvS : (fun s => OMA.S_mo_323422.sol g b s x) =ᶠ[nhds t] fun _ => 0 := by
        have hcont : Continuous fun s : ℝ => (1 + 2 * x) * Real.exp (2 * s) := by fun_prop
        have hopen : IsOpen {s : ℝ | (1 + 2 * x) * Real.exp (2 * s) < 1 + 2 * b} :=
          isOpen_lt hcont continuous_const
        filter_upwards [hopen.mem_nhds hlt] with s hs
        unfold OMA.S_mo_323422.sol
        rw [if_neg (not_le_of_gt hs)]
      have hEvY : (fun y => (1 + 2 * y) * OMA.S_mo_323422.sol g b t y) =ᶠ[nhds x] fun _ => 0 := by
        have hcont : Continuous fun y : ℝ => (1 + 2 * y) * Real.exp (2 * t) := by fun_prop
        have hopen : IsOpen {y : ℝ | (1 + 2 * y) * Real.exp (2 * t) < 1 + 2 * b} :=
          isOpen_lt hcont continuous_const
        filter_upwards [hopen.mem_nhds hlt] with y hy
        unfold OMA.S_mo_323422.sol
        rw [if_neg (not_le_of_gt hy), mul_zero]
      have hd1 : HasDerivAt (fun s => OMA.S_mo_323422.sol g b s x) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEvS
      have hd2 : HasDerivAt (fun y => (1 + 2 * y) * OMA.S_mo_323422.sol g b t y) 0 x :=
        (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hEvY
      exact ⟨hd1.differentiableAt, hd2.differentiableAt, by rw [hd1.deriv, hd2.deriv]⟩
    · have hEvS : (fun s => OMA.S_mo_323422.sol g b s x) =ᶠ[nhds t]
          fun s => (1 + 2 * b) / (1 + 2 * x) * g (s + Real.log ((1 + 2 * x) / (1 + 2 * b)) / 2) := by
        have hcont : Continuous fun s : ℝ => (1 + 2 * x) * Real.exp (2 * s) := by fun_prop
        have hopen : IsOpen {s : ℝ | 1 + 2 * b < (1 + 2 * x) * Real.exp (2 * s)} :=
          isOpen_lt continuous_const hcont
        filter_upwards [hopen.mem_nhds hgt] with s hs
        unfold OMA.S_mo_323422.sol
        rw [if_pos (le_of_lt hs)]
      have hEvY : (fun y => (1 + 2 * y) * OMA.S_mo_323422.sol g b t y) =ᶠ[nhds x]
          fun y => (1 + 2 * b) * g (t + Real.log ((1 + 2 * y) / (1 + 2 * b)) / 2) := by
        have hcont : Continuous fun y : ℝ => (1 + 2 * y) * Real.exp (2 * t) := by fun_prop
        have hopen1 : IsOpen {y : ℝ | 1 + 2 * b < (1 + 2 * y) * Real.exp (2 * t)} :=
          isOpen_lt continuous_const hcont
        have hopen2 : IsOpen {y : ℝ | (0 : ℝ) < 1 + 2 * y} :=
          isOpen_lt continuous_const (by fun_prop)
        filter_upwards [hopen1.mem_nhds hgt, hopen2.mem_nhds h1x] with y hy1 hy2
        unfold OMA.S_mo_323422.sol
        rw [if_pos (le_of_lt hy1)]
        field_simp [ne_of_gt hy2]
      let u := t + Real.log ((1 + 2 * x) / (1 + 2 * b)) / 2
      have hd1_inner : HasDerivAt (fun s => s + Real.log ((1 + 2 * x) / (1 + 2 * b)) / 2) 1 t := by
        simpa using (hasDerivAt_id t).add_const (Real.log ((1 + 2 * x) / (1 + 2 * b)) / 2)
      have hd1 : HasDerivAt (fun s => OMA.S_mo_323422.sol g b s x)
          ((1 + 2 * b) / (1 + 2 * x) * deriv g u) t := by
        have h := ((hg u).hasDerivAt.comp t hd1_inner).const_mul ((1 + 2 * b) / (1 + 2 * x))
        rw [mul_one] at h
        exact h.congr_of_eventuallyEq hEvS
      have hratio_pos : 0 < (1 + 2 * x) / (1 + 2 * b) := div_pos h1x h1b
      have hratio_deriv : HasDerivAt (fun y => (1 + 2 * y) / (1 + 2 * b)) (2 / (1 + 2 * b)) x := by
        have hlin : HasDerivAt (fun y => 1 + 2 * y) 2 x := by
          simpa using ((hasDerivAt_id x).const_mul 2).const_add 1
        exact hlin.div_const (1 + 2 * b)
      have hlog_deriv : HasDerivAt (fun y => Real.log ((1 + 2 * y) / (1 + 2 * b)))
          (2 / (1 + 2 * x)) x := by
        have h := hratio_deriv.log (ne_of_gt hratio_pos)
        convert h using 1
        field_simp [ne_of_gt h1x, ne_of_gt h1b]
      have hd2_inner : HasDerivAt (fun y => t + Real.log ((1 + 2 * y) / (1 + 2 * b)) / 2)
          (1 / (1 + 2 * x)) x := by
        have h := (hlog_deriv.div_const 2).const_add t
        have heq : (2 / (1 + 2 * x)) / 2 = 1 / (1 + 2 * x) := by ring
        rw [heq] at h
        exact h
      have hd2 : HasDerivAt (fun y => (1 + 2 * y) * OMA.S_mo_323422.sol g b t y)
          ((1 + 2 * b) / (1 + 2 * x) * deriv g u) x := by
        have h := ((hg u).hasDerivAt.comp x hd2_inner).const_mul (1 + 2 * b)
        have heq : (1 + 2 * b) * (deriv g u * (1 / (1 + 2 * x))) =
            (1 + 2 * b) / (1 + 2 * x) * deriv g u := by ring
        rw [heq] at h
        exact h.congr_of_eventuallyEq hEvY
      exact ⟨hd1.differentiableAt, hd2.differentiableAt, by rw [hd1.deriv, hd2.deriv]⟩
