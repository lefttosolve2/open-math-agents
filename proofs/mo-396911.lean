import OMAStatements.S_mo_396911

open OMA.S_mo_396911

private def sign (b : Bool) : ℝ := if b then 1 else -1

private theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> norm_num [sign]

private theorem sum_signs {m : ℕ} (i : Fin m) :
    (∑ s : Fin m → Bool, sign (s i)) = 0 := by
  classical
  let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
    Equiv.piCongrRight (fun j => if j = i then Equiv.boolNot else Equiv.refl Bool)
  have h := Equiv.sum_comp e (fun s => sign (s i))
  have he (s : Fin m → Bool) : sign (e s i) = - sign (s i) := by
    simp [e, Equiv.piCongrRight, sign]
    cases s i <;> simp
  simp_rw [he, Finset.sum_neg_distrib] at h
  linarith

private theorem rademacher_mgf {m : ℕ} (u : Fin m → ℝ) :
    (∑ s : Fin m → Bool, Real.exp (∑ i, u i * sign (s i))) / 2 ^ m ≤
      Real.exp (∑ i, (u i)^2 / 2) := by
  classical
  simp_rw [Real.exp_sum]
  rw [← Fintype.prod_sum (fun (i : Fin m) (b : Bool) => Real.exp (u i * sign b))]
  have htwo : (2 : ℝ) ^ m = ∏ _ : Fin m, (2 : ℝ) := by simp
  rw [htwo, ← Finset.prod_div_distrib]
  apply Finset.prod_le_prod
  · intro i _
    positivity
  · intro i _
    rw [Fintype.sum_bool]
    simpa [sign, Real.cosh_eq] using Real.cosh_le_exp_half_sq (u i)

theorem OMA.solution : type_of% @OMA.S_mo_396911.main := by
  intro K hK
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * K + 1)
  have hkR : (0 : ℝ) < k := by linarith
  have hk0 : (k : ℝ) ≠ 0 := hkR.ne'
  let m := k ^ 2
  let y (b : Bool) (s : Fin m → Bool) (i : Bool × Fin m) :=
    if i.1 = b then sign (s i.2) else 0
  let w (i : Bool × Fin m) : ℝ := if i.1 then 0 else (k : ℝ)⁻¹
  have hpow : (m : ℝ) = (k : ℝ)^2 := by simp [m]
  have hnormal : (∑ i, (w i)^2) = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [w, hpow, hk0]
  have hmeans (i : Bool × Fin m) : mean (fun b s => (y b s i)^2) = 1 / 2 := by
    rcases i with ⟨b, i⟩
    cases b <;> simp [mean, y, sign_sq, Fintype.card_fun, div_eq_mul_inv, pow_ne_zero]
  refine ⟨m, pow_pos (by exact_mod_cast hkR) _, y, w, fun i => ?_, hnormal, ?_, ?_, ?_, ?_⟩
  · dsimp [w]
    split <;> positivity
  · rintro ⟨b, i⟩
    cases b <;> simp [mean, y, sum_signs]
  · intro b s
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    cases b <;> simp [y, sign_sq]
  · intro v t
    have hproj (b : Bool) (s : Fin m → Bool) :
        t * (∑ i, v i * y b s i) = ∑ i, (t * v (b, i)) * sign (s i) := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases b <;> simp [y, Finset.mul_sum, mul_assoc]
    have hle (b : Bool) :
        Real.exp (∑ i, (t * v (b, i))^2 / 2) ≤
          Real.exp (t^2 * (∑ i, (v i)^2) / 2) := by
      apply Real.exp_le_exp.mpr
      simp_rw [mul_pow, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hfalse : 0 ≤ ∑ i : Fin m, (v (false, i))^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have htrue : 0 ≤ ∑ i : Fin m, (v (true, i))^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      cases b
      · exact le_add_of_nonneg_left htrue
      · exact le_add_of_nonneg_right hfalse
    simp only [mean, hproj]
    have h1 := (rademacher_mgf (fun i => t * v (false, i))).trans (hle false)
    have h2 := (rademacher_mgf (fun i => t * v (true, i))).trans (hle true)
    rw [mul_comm (2 : ℝ), ← div_div, add_div]
    linarith
  · simp_rw [hmeans]
    have hdeviation (b : Bool) (s : Fin m → Bool) :
        |∑ i, w i * ((y b s i)^2 - 1 / 2)| = (k : ℝ) / 2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases b <;> simp [w, y, sign_sq, hpow, hk0, abs_mul, abs_of_nonneg hkR.le] <;>
        field_simp <;> ring
    simp_rw [hdeviation]
    have hmean (x : ℝ) : mean (m := m) (fun _ _ => x) = x := by
      simp [mean, Fintype.card_fun]
      field_simp
      ring
    rw [hmean]
    have hc : 1 < (k : ℝ) / 2 / K := (lt_div_iff₀ hK).2 (by linarith)
    linarith [Real.add_one_le_exp ((k : ℝ) / 2 / K)]
