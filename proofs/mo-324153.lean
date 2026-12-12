import OMAStatements.S_mo_324153

open OMA.S_mo_324153

theorem OMA.solution : type_of% @OMA.S_mo_324153.main := by
  intro p f m d hp hf hd P Q hQ h
  haveI := Fact.mk hp
  have hdR : (d:ℝ) ≠ 0 := by positivity
  have hdq : (d:ℚ) ≠ 0 := by positivity
  have hfq : (f:ℚ) ≠ 0 := by positivity
  have key : ∀ i, (P.coeff i ≠ 0 ↔ Q.coeff i ≠ 0) ∧ (P.coeff i ≠ 0 →
      (P.natDegree:ℚ)/2 - i + (padicValInt p (P.coeff i) : ℚ)/f
        = (m:ℚ)/d + (padicValInt p (Q.coeff i) : ℚ)/f) := by
    intro i
    have hi : ((p:ℝ)^f)^((P.natDegree:ℝ)/2) * (P.coeff i:ℝ)
        = ((p:ℝ)^f)^((m:ℝ)/d) * ((p:ℝ)^f)^i * (Q.coeff i:ℝ) := h i
    have hq : (0:ℝ) ≤ (p:ℝ)^f := by positivity
    have e1 : (((p:ℝ)^f)^((P.natDegree:ℝ)/2))^(2*d) = (p:ℝ)^(f*(P.natDegree*d)) := by
      rw [← Real.rpow_natCast (((p:ℝ)^f)^((P.natDegree:ℝ)/2)) (2*d), ← Real.rpow_mul hq,
        show ((P.natDegree:ℝ)/2 * ((2*d:ℕ):ℝ)) = ((P.natDegree*d : ℕ):ℝ) by push_cast; ring,
        Real.rpow_natCast, ← pow_mul]
    have e2 : (((p:ℝ)^f)^((m:ℝ)/d))^(2*d) = (p:ℝ)^(f*(2*m)) := by
      rw [← Real.rpow_natCast (((p:ℝ)^f)^((m:ℝ)/d)) (2*d), ← Real.rpow_mul hq,
        show ((m:ℝ)/d * ((2*d:ℕ):ℝ)) = ((2*m : ℕ):ℝ) by
          push_cast; rw [div_mul_eq_mul_div, div_eq_iff hdR]; ring,
        Real.rpow_natCast, ← pow_mul]
    have e3 : (((p:ℝ)^f)^i)^(2*d) = (p:ℝ)^(f*i*(2*d)) := by rw [← pow_mul, ← pow_mul, mul_assoc]
    have h2 := congrArg (fun x : ℝ => x ^ (2*d)) hi
    simp only [mul_pow] at h2
    rw [e1, e2, e3] at h2
    have hR : (p:ℝ)^(f*(P.natDegree*d)) * (P.coeff i:ℝ)^(2*d)
        = (p:ℝ)^(f*(2*m) + f*i*(2*d)) * (Q.coeff i:ℝ)^(2*d) := by rw [pow_add]; exact h2
    have hZ : (p:ℤ)^(f*(P.natDegree*d)) * (P.coeff i)^(2*d)
        = (p:ℤ)^(f*(2*m) + f*i*(2*d)) * (Q.coeff i)^(2*d) := by exact_mod_cast hR
    have hiff : P.coeff i ≠ 0 ↔ Q.coeff i ≠ 0 := by
      constructor
      · intro hP hQ0
        rw [hQ0] at hZ
        simp [hp.ne_zero, hd.ne'] at hZ
        exact hP hZ
      · intro hQ' hP0
        rw [hP0] at hZ
        simp [hp.ne_zero, hd.ne'] at hZ
        exact hQ' hZ
    refine ⟨hiff, fun hP => ?_⟩
    have hQi := hiff.mp hP
    have hA := congrArg Int.natAbs hZ
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hA
    have hv := congrArg (padicValNat p) hA
    rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hP)),
      padicValNat.mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hQi)),
      padicValNat.prime_pow, padicValNat.prime_pow, padicValNat.pow, padicValNat.pow] at hv
    have hv' : ((f*(P.natDegree*d) + 2*d*padicValNat p (P.coeff i).natAbs : ℕ) : ℚ)
        = ((f*(2*m) + f*i*(2*d) + 2*d*padicValNat p (Q.coeff i).natAbs : ℕ) : ℚ) := by
      exact_mod_cast hv
    push_cast at hv'
    unfold padicValInt
    linear_combination (norm := (field_simp; ring)) hv' / (2*d*f)
  obtain ⟨i0, hi0⟩ := hQ
  have hQ0 : Q.coeff i0 ≠ 0 := fun h0 => hi0 (h0 ▸ dvd_zero _)
  constructor
  · have hP0 := (key i0).1.mpr hQ0
    refine ⟨i0, hP0, ?_⟩
    rw [(key i0).2 hP0, padicValInt.eq_zero_of_not_dvd hi0]
    simp
  · rintro y ⟨i, hPi, rfl⟩
    rw [(key i).2 hPi]
    have : (0:ℚ) ≤ (padicValInt p (Q.coeff i) : ℚ)/f := by positivity
    linarith
