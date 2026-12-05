import OMAStatements.S_arxiv_2610_22629

open OMA.S_arxiv_2610_22629

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22629.main := by
  intro K A _ _ _ h2 br
  have hcancel : ∀ a b : A, (2 : A) * a = (2 : A) * b → a = b := by
    intro a b hab
    have h2' : ((2 : K) : K)⁻¹ * (2 : K) = 1 := inv_mul_cancel₀ h2
    have hsmul : (2 : K) • a = (2 : K) • b := by
      simpa [Algebra.smul_def, map_ofNat] using hab
    calc a = (1 : K) • a := (one_smul K a).symm
      _ = ((2 : K)⁻¹ * (2 : K)) • a := by rw [h2']
      _ = (2 : K)⁻¹ • ((2 : K) • a) := by rw [mul_smul]
      _ = (2 : K)⁻¹ • ((2 : K) • b) := by rw [hsmul]
      _ = ((2 : K)⁻¹ * (2 : K)) • b := by rw [mul_smul]
      _ = (1 : K) • b := by rw [h2']
      _ = b := one_smul K b
  constructor
  · rintro ⟨halt, hjac, htl⟩
    have hskew : ∀ x y : A, br x y = - br y x := by
      intro x y
      have h0 := halt (x + y)
      simp only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] at h0
      exact eq_neg_of_add_eq_zero_right h0
    let D : Derivation K A A :=
      { toFun := fun x => br 1 x
        map_add' := fun x y => map_add (br 1) x y
        map_smul' := fun c x => map_smul (br 1) c x
        map_one_eq_zero' := halt 1
        leibniz' := fun a b => by
          have h1 := htl 1 b a
          rw [mul_one] at h1
          have h2' := htl 1 a b
          rw [mul_one, mul_comm b a] at h2'
          have hadd : (2 : A) * (br 1 (a * b)) = (2 : A) * (a • br 1 b + b • br 1 a) := by
            simp only [smul_eq_mul]
            rw [hskew b a] at h2'
            have hsum := congrArg₂ (· + ·) h1 h2'
            linear_combination -hsum
          exact hcancel _ _ hadd }
    refine ⟨D, ?_, ?_⟩
    · intro x y
      have h1 := htl 1 y x
      rw [mul_one] at h1
      have h2' := htl 1 x y
      rw [mul_one, mul_comm y x] at h2'
      have hsub : (2 : A) * br x y = (2 : A) * (x * D y - y * D x) := by
        change (2 : A) * br x y = (2 : A) * (x * br 1 y - y * br 1 x)
        rw [hskew y x] at h2'
        have hdiff := congrArg₂ (· - ·) h1 h2'
        linear_combination -hdiff
      exact hcancel _ _ hsub
    · intro D' hD'
      ext x
      have hx := hD' 1 x
      rw [one_mul, D'.map_one_eq_zero, mul_zero, sub_zero] at hx
      exact hx.symm
  · rintro ⟨D, hbr, _⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [hbr x x, sub_self]
    · intro x y z
      simp only [hbr, map_sub, D.leibniz, smul_eq_mul]
      ring
    · intro x y z
      simp only [hbr, D.leibniz, smul_eq_mul]
      ring
