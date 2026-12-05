import OMAStatements.S_mo_359178

-- Problem: Hilbert scheme of points concentrated in a given point
-- Upstream: formal-conjectures statements/mo-359178.lean:0 (declaration OMA.S_mo_359178.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_359178 Polynomial

private lemma eps_sq : q 2 X * q 2 X = 0 := by
  rw [← map_mul, show (X : ℂ[X]) * X = X ^ 2 by ring]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private lemma red_q3 (p : ℂ[X]) : red (q 3 p) = q 2 p := rfl

private lemma ker_red_mul_delta {z : J 3} (hz : red z = 0) : q 3 X * z = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hmem : p ∈ Ideal.span ({(X : ℂ[X]) ^ 2} : Set ℂ[X]) :=
    Ideal.Quotient.eq_zero_iff_mem.mp hz
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  change q 3 X * q 3 p = 0
  rw [← map_mul, hr, show X * (X ^ 2 * r) = X ^ 3 * r by ring]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩)

private lemma ker_red_mul_ker_red {z w : J 3} (hz : red z = 0) (hw : red w = 0) : z * w = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨p', rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hw)
  rw [← map_mul, hr, hr', show X ^ 2 * r * (X ^ 2 * r') = X ^ 3 * (X * r * r') by ring]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨X * r * r', rfl⟩)

private lemma six_delta_sq_ne_zero : (6 : J 3) * (q 3 X * q 3 X) ≠ 0 := by
  intro h
  have hq : q 3 (6 * X ^ 2) = 0 := by
    simpa [map_mul, map_ofNat, pow_two] using h
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  have hc := congrArg (fun f : ℂ[X] => f.coeff 2) hr
  have hlhs : ((6 : ℂ[X]) * X ^ 2).coeff 2 = 6 := by simp
  have hrhs : (X ^ 3 * r).coeff 2 = 0 := by
    rw [Polynomial.coeff_X_pow_mul']
    simp
  rw [hlhs, hrhs] at hc
  norm_num at hc

theorem OMA.solution : type_of% @OMA.S_mo_359178.main := by
  let ε : J 2 := q 2 X
  let A : Mat (J 2) := !![0, 0, 0; 1, ε, 0; 0, 0, -ε]
  let B : Mat (J 2) := !![0, 0, 0; 0, 0, 0; 1, -ε, 0]
  have hε2 : ε * ε = 0 := eps_sq
  refine ⟨A, B, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [A]
    · intro i; fin_cases i <;> simp [B]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, B, Matrix.mul_apply, Fin.sum_univ_three] <;>
        linear_combination 2 * hε2
    · intro u v k
      let M : Mat (J 2) := u • A + v • B
      have hM2 : M ^ 2 = !![0, 0, 0; u * u * ε, 0, 0; -(2 * u * v * ε), 0, 0] := by
        rw [pow_two]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [M, A, B, Matrix.mul_apply, Fin.sum_univ_three] <;>
          (first | (ring; done) | linear_combination (u * u) * hε2)
      have hM3 : M ^ 3 = 0 := by
        rw [pow_succ, hM2]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [M, A, B, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases k
      · change Matrix.trace (M ^ 1) = 0
        rw [pow_one]
        simp [M, A, B, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
        ring
      · change Matrix.trace (M ^ 2) = 0
        rw [hM2]
        simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
      · change Matrix.trace (M ^ 3) = 0
        rw [hM3]
        simp
  · rintro ⟨C, D, ⟨hC0, hD0, hCD, htr⟩, hCmap, hDmap⟩
    let δ : J 3 := q 3 X
    have hC_00 : C 0 0 = 0 := by simpa using hC0 0
    have hC_10 : C 1 0 = 1 := by simpa using hC0 1
    have hC_20 : C 2 0 = 0 := by simpa using hC0 2
    have hD_20 : D 2 0 = 1 := by simpa using hD0 2
    have hredC : ∀ i j, red (C i j) = A i j := fun i j => congrFun (congrFun hCmap i) j
    have hredD : ∀ i j, red (D i j) = B i j := fun i j => congrFun (congrFun hDmap i) j
    have hrC12 : red (C 1 2) = 0 := by simpa [A] using hredC 1 2
    have hrC21 : red (C 2 1) = 0 := by simpa [A] using hredC 2 1
    have hrD11 : red (D 1 1) = 0 := by simpa [B] using hredD 1 1
    have hrD22 : red (D 2 2) = 0 := by simpa [B] using hredD 2 2
    have hrC11 : red (C 1 1 - δ) = 0 := by
      rw [map_sub, hredC 1 1]; simp [A, δ, ε, red_q3]
    have hrC22 : red (C 2 2 + δ) = 0 := by
      rw [map_add, hredC 2 2]; simp [A, δ, ε, red_q3]
    have hrD21 : red (D 2 1 + δ) = 0 := by
      rw [map_add, hredD 2 1]; simp [B, δ, ε, red_q3]
    have hmul_C22_D21 : C 2 2 * D 2 1 = δ * δ := by
      have h1 : (C 2 2 + δ) * (D 2 1 + δ) = 0 := ker_red_mul_ker_red hrC22 hrD21
      have h2 : δ * (C 2 2 + δ) = 0 := ker_red_mul_delta hrC22
      have h3 : δ * (D 2 1 + δ) = 0 := ker_red_mul_delta hrD21
      linear_combination h1 - h2 - h3
    have hmul_D21_C11 : D 2 1 * C 1 1 = -(δ * δ) := by
      have h1 : (D 2 1 + δ) * (C 1 1 - δ) = 0 := ker_red_mul_ker_red hrD21 hrC11
      have h2 : δ * (D 2 1 + δ) = 0 := ker_red_mul_delta hrD21
      have h3 : δ * (C 1 1 - δ) = 0 := ker_red_mul_delta hrC11
      linear_combination h1 + h2 - h3
    have hmul_C11_sq : C 1 1 * C 1 1 = δ * δ := by
      have h1 : (C 1 1 - δ) * (C 1 1 - δ) = 0 := ker_red_mul_ker_red hrC11 hrC11
      have h2 : δ * (C 1 1 - δ) = 0 := ker_red_mul_delta hrC11
      linear_combination h1 + 2 * h2
    have hmul_C22_sq : C 2 2 * C 2 2 = δ * δ := by
      have h1 : (C 2 2 + δ) * (C 2 2 + δ) = 0 := ker_red_mul_ker_red hrC22 hrC22
      have h2 : δ * (C 2 2 + δ) = 0 := ker_red_mul_delta hrC22
      linear_combination h1 - 2 * h2
    have hcomm21 : (C * D) 2 1 = (D * C) 2 1 := congrFun (congrFun hCD 2) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hC_20, hD_20, zero_mul, one_mul,
      zero_add] at hcomm21
    rw [ker_red_mul_ker_red hrC21 hrD11, zero_add, hmul_C22_D21,
      hmul_D21_C11, ker_red_mul_ker_red hrD22 hrC21, add_zero] at hcomm21
    have hC01 : C 0 1 = 2 * (δ * δ) := by linear_combination -hcomm21
    have htr2 : Matrix.trace (((1 : J 3) • C + (0 : J 3) • D) ^ 2) = 0 :=
      htr 1 0 ⟨1, by decide⟩
    rw [show (1 : J 3) • C + (0 : J 3) • D = C by ext i j; simp, pow_two] at htr2
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.mul_apply,
      hC_00, hC_10, hC_20, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero] at htr2
    rw [hmul_C11_sq, ker_red_mul_ker_red hrC12 hrC21, ker_red_mul_ker_red hrC21 hrC12,
      hmul_C22_sq, hC01] at htr2
    have h6 : (6 : J 3) * (δ * δ) = 0 := by linear_combination htr2
    exact six_delta_sq_ne_zero h6
