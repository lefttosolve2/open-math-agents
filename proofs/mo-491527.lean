import OMAStatements.S_mo_491527

open OMA.S_mo_491527
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_491527.main := by
  constructor
  · intro n cube f g h φ x
    constructor
    · rintro ⟨r, hr, he⟩
      refine ⟨r, fun i => ((g i).eval x * r i)⁻¹, fun i => Real.sqrt (r i), ?_, ?_, ?_⟩
      · intro i
        have hri := (hr i).1
        cases hc : cube i with
        | false =>
          simp [OMA.S_mo_491527.IsRadical, hc] at hri
          simpa [hc] using And.intro hri.2 (Real.sq_sqrt hri.1).symm
        | true =>
          simpa [OMA.S_mo_491527.IsRadical, hc] using hri
      · intro i
        exact mul_inv_cancel₀ (hr i).2
      · simpa only [div_eq_mul_inv] using he
    · rintro ⟨r, v, z, hr, hv, he⟩
      have hn (i) : (g i).eval x * r i ≠ 0 := fun hz => by simpa [hz] using hv i
      refine ⟨r, ?_, ?_⟩
      · intro i
        refine ⟨?_, hn i⟩
        have hri := hr i
        cases hc : cube i with
        | false =>
          simp [hc] at hri
          simpa [OMA.S_mo_491527.IsRadical, hc] using And.intro (hri.2 ▸ sq_nonneg (z i)) hri.1
        | true =>
          simpa [OMA.S_mo_491527.IsRadical, hc] using hri
      · have hi (i) : v i = ((g i).eval x * r i)⁻¹ := by
          calc
            v i = 1 * v i := (one_mul _).symm
            _ = (((g i).eval x * r i)⁻¹ * ((g i).eval x * r i)) * v i := by
              rw [inv_mul_cancel₀ (hn i)]
            _ = ((g i).eval x * r i)⁻¹ := by rw [mul_assoc, hv, mul_one]
        simpa only [div_eq_mul_inv, ← hi] using he
  · refine ⟨Polynomial.X, 1, Polynomial.X ^ 2, 1, ?_, ?_⟩
    · refine ⟨-1, ?_, ?_, ?_⟩ <;> norm_num
    · intro P hP
      apply P.eq_zero_of_infinite_isRoot
      refine (Set.Ioi_infinite (0 : ℝ)).mono ?_
      intro x hx
      have hx' : 0 < x := hx
      apply hP
      · simpa using sq_pos_of_pos hx'
      · simp
      · simp [Real.sqrt_sq hx'.le, hx'.ne']
