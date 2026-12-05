import OMAStatements.S_mo_222184

theorem OMA.solution : type_of% @OMA.S_mo_222184.main := by
  intro a b hab m C S p q T
  obtain ⟨h, hh⟩ : ∃ h : ℝ, b - a = 2 * h := ⟨(b - a) / 2, by ring⟩
  have h0 : 0 < h := by linarith
  have hC : Continuous C := by simp only [C]; fun_prop
  have hS : Continuous S := by simp only [S]; fun_prop
  have hcomp : ∀ f : ℝ → ℝ, (∫ v in a..b, f (v - m)) = ∫ v in (-h)..h, f v := by
    intro f
    rw [intervalIntegral.integral_comp_sub_right]
    congr 1 <;> simp only [m] <;> linarith
  have hCC : (∫ v in a..b, C v * C v) = p := by
    have e := hcomp (fun w => Real.cos w ^ 2)
    simp only [sq] at e
    simp only [C, p, e, hh]
    simp only [← sq]
    rw [integral_cos_sq, Real.sin_two_mul]
    simp only [Real.cos_neg, Real.sin_neg]
    ring
  have hSS : (∫ v in a..b, S v * S v) = q := by
    have e := hcomp (fun w => Real.sin w ^ 2)
    simp only [sq] at e
    simp only [S, q, e, hh]
    simp only [← sq]
    rw [integral_sin_sq, Real.sin_two_mul]
    simp only [Real.cos_neg, Real.sin_neg]
    ring
  have hCS : (∫ v in a..b, C v * S v) = 0 := by
    have e := hcomp (fun w => Real.cos w * Real.sin w)
    simp only [C, S, e]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w => Real.sin w * Real.sin w / 2)
      (fun x _ => ?_) ((by fun_prop : Continuous fun w => Real.cos w * Real.sin w).intervalIntegrable _ _)]
    · simp
    · have := ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_sin x)).div_const 2
      exact this.congr_deriv (by ring)
  have hSC : (∫ v in a..b, S v * C v) = 0 := by
    simp only [mul_comm (S _)]
    exact hCS
  have h5 : ∀ g, Continuous g → ∀ u, T g u =
      C u * (∫ v in a..b, C v * g v) + S u * (∫ v in a..b, S v * g v) := by
    intro g hg u
    have e : ∀ v, Real.cos (u - v) * g v = C u * (C v * g v) + S u * (S v * g v) := by
      intro v
      simp only [C, S]
      rw [show u - v = (u - m) - (v - m) by ring, Real.cos_sub]
      ring
    simp only [T, e]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun v => C u * (C v * g v)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun v => S u * (S v * g v)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hp : 0 < p := by
    simp only [p, hh]
    rcases le_or_gt (2 * h) 1 with h1 | h1
    · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * h) (by linarith) (by linarith [Real.pi_gt_three])
      linarith
    · linarith [Real.neg_one_le_sin (2 * h)]
  have hq : 0 < q := by
    simp only [q, hh]
    linarith [Real.sin_lt (by linarith : (0:ℝ) < 2 * h)]
  have h3 : ∀ u, T C u = p * C u := by
    intro u
    rw [h5 C hC u, hCC, hSC]
    ring
  have h4 : ∀ u, T S u = q * S u := by
    intro u
    rw [h5 S hS u, hCS, hSS]
    ring
  refine ⟨hp, hq, h3, h4, h5, ?_, ?_⟩
  · intro g hg
    constructor
    · intro hT
      have e1 := hT m
      have e2 := hT (m + Real.pi / 2)
      rw [h5 g hg] at e1 e2
      simp only [C, S, sub_self, Real.cos_zero, Real.sin_zero, add_sub_cancel_left,
        Real.cos_pi_div_two, Real.sin_pi_div_two] at e1 e2
      constructor <;> linarith
    · rintro ⟨e1, e2⟩ u
      rw [h5 g hg, e1, e2]
      ring
  · intro l hl
    constructor
    · rintro ⟨g, hg, hg0, hT⟩
      set α := ∫ v in a..b, C v * g v with hα
      set β := ∫ v in a..b, S v * g v with hβ
      have hlg : ∀ u, l * g u = C u * α + S u * β := fun u => by rw [← hT u, h5 g hg u]
      have hA : l * α = p * α := by
        calc l * α = ∫ v in a..b, C v * (l * g v) := by
                rw [hα, ← intervalIntegral.integral_const_mul]
                congr 1
                funext v
                ring
          _ = ∫ v in a..b, (α * (C v * C v) + β * (C v * S v)) := by
                congr 1
                funext v
                rw [hlg]
                ring
          _ = p * α := by
                rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun v => α * (C v * C v)).intervalIntegrable _ _)
                  ((by fun_prop : Continuous fun v => β * (C v * S v)).intervalIntegrable _ _),
                  intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hCC, hCS]
                ring
      have hB : l * β = q * β := by
        calc l * β = ∫ v in a..b, S v * (l * g v) := by
                rw [hβ, ← intervalIntegral.integral_const_mul]
                congr 1
                funext v
                ring
          _ = ∫ v in a..b, (α * (S v * C v) + β * (S v * S v)) := by
                congr 1
                funext v
                rw [hlg]
                ring
          _ = q * β := by
                rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun v => α * (S v * C v)).intervalIntegrable _ _)
                  ((by fun_prop : Continuous fun v => β * (S v * S v)).intervalIntegrable _ _),
                  intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hSC, hSS]
                ring
      by_cases ha : α = 0
      · by_cases hb : β = 0
        · exfalso
          apply hg0
          funext u
          have := hlg u
          rw [ha, hb] at this
          simpa [hl] using this
        · exact Or.inr (mul_right_cancel₀ hb hB)
      · exact Or.inl (mul_right_cancel₀ ha hA)
    · rintro (rfl | rfl)
      · refine ⟨C, hC, fun hz => ?_, h3⟩
        have := congrFun hz m
        simp [C] at this
      · refine ⟨S, hS, fun hz => ?_, h4⟩
        have := congrFun hz (m + Real.pi / 2)
        simp [S] at this
