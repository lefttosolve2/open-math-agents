import OMAStatements.S_mo_472734

open NumberField NumberField.InfinitePlace

theorem OMA.solution : type_of% @OMA.S_mo_472734.main := by
  intro K _ _
  let n := Module.finrank ℚ K
  let r := nrComplexPlaces K
  let D := |(discr K : ℝ)|
  change (n:ℝ)^n / (n.factorial:ℝ) * (Real.pi/4)^((n:ℝ)/2) ≤ D
  obtain ⟨x,hx,hn⟩ := exists_ne_zero_mem_ringOfIntegers_of_norm_le_mul_sqrt_discr K
  have h_norm : (1:ℝ) ≤ |Algebra.norm ℚ (x : K)| := by
    rw [← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs, Rat.cast_intCast, Int.cast_le]
    exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)
  have h1 : (1:ℝ) ≤ (4 / Real.pi)^r * (n.factorial:ℝ) / (n:ℝ)^n * Real.sqrt D :=
    h_norm.trans hn
  have hnpos : 0 < (n:ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hp : 0 < Real.pi / 4 := by positivity
  have hpr : (Real.pi / 4)^r * (4/Real.pi)^r = 1 := by
    rw [← mul_pow, show Real.pi/4*(4/Real.pi)=1 by field_simp, one_pow]
  have ha : (n:ℝ)^n / (n.factorial:ℝ) * (Real.pi/4)^r ≤ Real.sqrt D := by
    have hfac : 0 < (n.factorial:ℝ) := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ (n:ℝ)^n / (n.factorial:ℝ) * (Real.pi/4)^r by positivity)
    have hcancel : ((n:ℝ)^n / (n.factorial:ℝ) * (Real.pi/4)^r) *
        ((4/Real.pi)^r * (n.factorial:ℝ) / (n:ℝ)^n * Real.sqrt D) = Real.sqrt D := by
      have hh : ((n:ℝ)^n / (n.factorial:ℝ)) * ((n.factorial:ℝ) / (n:ℝ)^n) = 1 := by
        field_simp [hnpos.ne', hfac.ne']
      calc
        _ = (((n:ℝ)^n / (n.factorial:ℝ)) * ((n.factorial:ℝ) / (n:ℝ)^n)) *
          ((Real.pi/4)^r * (4/Real.pi)^r) * Real.sqrt D := by ring
        _ = _ := by rw [hh,hpr,one_mul,one_mul]
    simpa only [mul_one,hcancel] using h2
  have hrn : (r:ℝ) ≤ (n:ℝ)/2 := by
    have h := card_add_two_mul_card_eq_rank K
    have hh : 2*r ≤ n := by omega
    have hh' : (2:ℝ)*r ≤ n := by exact_mod_cast hh
    linarith
  have hpow : (Real.pi/4)^((n:ℝ)/2) ≤ (Real.pi/4)^r := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hp (by linarith [Real.pi_lt_four]) hrn
  have hD : 1 ≤ D := by
    unfold D
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans (ha.trans (Real.sqrt_le_self_iff.mpr (Or.inr hD)))
