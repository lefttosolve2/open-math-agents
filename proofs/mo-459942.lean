import OMAStatements.S_mo_459942

open OMA.S_mo_459942

theorem OMA.solution : type_of% @OMA.S_mo_459942.main := by
  rintro ⟨u, hu, hL, C, hC, hb⟩
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv u) := by
    have h1 : ContDiff ℝ 1 (deriv u) := by
      have := (contDiff_succ_iff_deriv (n := 1) (f := u)).mp (by rw [one_add_one_eq_two]; exact hu)
      exact this.2.2
    exact h1.differentiable (by norm_num)
  have hpos : ∀ x, 0 < u x := by
    intro x
    have h1 := (hb x).2
    have h2 : 0 < 1 / (x ^ 2 + 1) := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hC.le hneg]
  have hs : ∀ x : ℝ, 0 < √(1 + x ^ 2) := fun x => Real.sqrt_pos.mpr (by positivity)
  have hs2 : ∀ x : ℝ, √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := fun x =>
    Real.sq_sqrt (by positivity)
  set w : ℝ → ℝ := fun x => (1 + x ^ 2) * deriv u x + x * u x with hwdef
  have hw : ∀ x, HasDerivAt w ((1 + x ^ 2) * deriv (deriv u) x + 3 * x * deriv u x + u x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).const_add 1
    have h2 : HasDerivAt w (2 * x * deriv u x + (1 + x ^ 2) * deriv (deriv u) x
        + (1 * u x + x * deriv u x)) x :=
      (h1.mul (hd1 x).hasDerivAt).add ((hasDerivAt_id x).mul (hd x).hasDerivAt)
    exact h2.congr_deriv (by ring)
  have hwd : ∀ x, deriv w x ≤ 0 := by
    intro x
    rw [(hw x).deriv]
    exact hL x
  have hwanti : Antitone w :=
    antitone_of_deriv_nonpos (fun x => (hw x).differentiableAt) hwd
  have hq : ∀ x, HasDerivAt (fun x : ℝ => √(1 + x ^ 2) * u x) (w x / √(1 + x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).const_add 1
    have h2 : HasDerivAt (fun y : ℝ => √(1 + y ^ 2) * u y)
        (2 * x / (2 * √(1 + x ^ 2)) * u x + √(1 + x ^ 2) * deriv u x) x :=
      (h1.sqrt (by positivity)).mul (hd x).hasDerivAt
    refine h2.congr_deriv ?_
    have := hs x
    simp only [hwdef]
    field_simp
    rw [hs2 x]
    ring
  have hqpos : ∀ x, 0 < √(1 + x ^ 2) * u x := fun x => mul_pos (hs x) (hpos x)
  have has : ∀ x, HasDerivAt Real.arsinh (√(1 + x ^ 2))⁻¹ x := Real.hasDerivAt_arsinh
  -- w is nonnegative
  have hwnn : ∀ a, 0 ≤ w a := by
    intro a
    by_contra hneg
    push Not at hneg
    set c := -w a with hc
    have hcpos : 0 < c := by linarith
    have hmono : AntitoneOn (fun x => √(1 + x ^ 2) * u x + c * Real.arsinh x) (Set.Ici a) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici a)
      · exact fun x _ => ((hq x).add ((has x).const_mul c)).continuousAt.continuousWithinAt
      · exact fun x _ => ((hq x).add ((has x).const_mul c)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx' : a ≤ x := le_of_lt hx
        have hh : HasDerivAt (fun x => √(1 + x ^ 2) * u x + c * Real.arsinh x)
            (w x / √(1 + x ^ 2) + c * (√(1 + x ^ 2))⁻¹) x := (hq x).add ((has x).const_mul c)
        rw [hh.deriv]
        have hwx : w x ≤ w a := hwanti hx'
        have hsx := hs x
        have : (w x / √(1 + x ^ 2) + c * (√(1 + x ^ 2))⁻¹) = (w x + c) / √(1 + x ^ 2) := by
          field_simp
        rw [this]
        apply div_nonpos_of_nonpos_of_nonneg _ hsx.le
        linarith
    set K := √(1 + a ^ 2) * u a + c * Real.arsinh a with hK
    set x := max a (Real.sinh (K / c)) with hx
    have hax : a ≤ x := le_max_left _ _
    have h1 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hax) hax
    have h2 : K / c ≤ Real.arsinh x := by
      have := Real.arsinh_le_arsinh.mpr (le_max_right a (Real.sinh (K / c)))
      rwa [Real.arsinh_sinh] at this
    have h3 : K ≤ c * Real.arsinh x := by
      rw [div_le_iff₀ hcpos] at h2
      linarith
    have := hqpos x
    linarith
  have hwnp : ∀ a, w a ≤ 0 := by
    intro a
    by_contra hneg
    push Not at hneg
    set c := w a with hc
    have hmono : MonotoneOn (fun x => √(1 + x ^ 2) * u x - c * Real.arsinh x) (Set.Iic a) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic a)
      · exact fun x _ => ((hq x).sub ((has x).const_mul c)).continuousAt.continuousWithinAt
      · exact fun x _ => ((hq x).sub ((has x).const_mul c)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Iic] at hx
        have hx' : x ≤ a := le_of_lt hx
        have hh : HasDerivAt (fun x => √(1 + x ^ 2) * u x - c * Real.arsinh x)
            (w x / √(1 + x ^ 2) - c * (√(1 + x ^ 2))⁻¹) x := (hq x).sub ((has x).const_mul c)
        rw [hh.deriv]
        have hwx : w a ≤ w x := hwanti hx'
        have hsx := hs x
        have : (w x / √(1 + x ^ 2) - c * (√(1 + x ^ 2))⁻¹) = (w x - c) / √(1 + x ^ 2) := by
          field_simp
        rw [this]
        apply div_nonneg _ hsx.le
        linarith
    set K := √(1 + a ^ 2) * u a - c * Real.arsinh a with hK
    set x := min a (Real.sinh (-(K / c))) with hx
    have hax : x ≤ a := min_le_left _ _
    have h1 := hmono (Set.mem_Iic.mpr hax) (Set.mem_Iic.mpr le_rfl) hax
    have h2 : Real.arsinh x ≤ -(K / c) := by
      have := Real.arsinh_le_arsinh.mpr (min_le_right a (Real.sinh (-(K / c))))
      rwa [Real.arsinh_sinh] at this
    have h3 : c * Real.arsinh x ≤ -K := by
      have h4 : K / c ≤ -Real.arsinh x := by linarith
      rw [div_le_iff₀ hneg] at h4
      linarith
    have := hqpos x
    linarith
  have hw0 : ∀ x, w x = 0 := fun x => le_antisymm (hwnp x) (hwnn x)
  have hqconst : ∀ x, √(1 + x ^ 2) * u x = √(1 + 0 ^ 2) * u 0 := by
    have hdiff : Differentiable ℝ (fun x : ℝ => √(1 + x ^ 2) * u x) := fun x => (hq x).differentiableAt
    have hder : ∀ x, deriv (fun x : ℝ => √(1 + x ^ 2) * u x) x = 0 := by
      intro x
      rw [(hq x).deriv, hw0 x, zero_div]
    intro x
    exact is_const_of_deriv_eq_zero hdiff hder x 0
  set K := √(1 + 0 ^ 2) * u 0 with hK
  have hKpos : 0 < K := by
    rw [hK]
    exact hqpos 0
  set x := C / K + 1 with hx
  have hxpos : 0 < x := by positivity
  have h1 := (hb x).1
  have h2 : u x ≤ C / (x ^ 2 + 1) := by
    rw [div_le_iff₀ hC] at h1
    have h7 : 1 / (x ^ 2 + 1) * C = C / (x ^ 2 + 1) := by ring
    linarith
  have h3 : K = √(1 + x ^ 2) * u x := (hqconst x).symm
  have hsx := hs x
  have hsx2 := hs2 x
  have h4 : K * √(1 + x ^ 2) ≤ C := by
    rw [h3]
    have : √(1 + x ^ 2) * u x * √(1 + x ^ 2) = (1 + x ^ 2) * u x := by
      nlinarith
    rw [this]
    have h5 : (1 + x ^ 2) * u x ≤ (1 + x ^ 2) * (C / (x ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h6 : (1 + x ^ 2) * (C / (x ^ 2 + 1)) = C := by
      field_simp
      ring
    linarith
  have h5 : x ≤ √(1 + x ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have h6 : C < K * x := by
    rw [hx]
    have : K * (C / K + 1) = C + K := by field_simp
    rw [this]
    linarith
  nlinarith
