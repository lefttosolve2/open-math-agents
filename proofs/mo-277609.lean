import OMAStatements.S_mo_277609

open Polynomial Matrix OMA.S_mo_277609

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277609.main) := by
  intro h
  let M : Mat P := !![Polynomial.X, 0; 0, 1]
  have hM_inj : Function.Injective M.mulVec := by
    intro v w hvw
    have h0 := congrFun hvw 0
    have h1 := congrFun hvw 1
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have hM_range : Set.range M.mulVec = kerSections := by
    ext w
    simp only [Set.mem_range, kerSections, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, rfl⟩
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro hw
      have hdvd : Polynomial.X ∣ w 0 :=
        Polynomial.X_dvd_iff.mpr (by rwa [Polynomial.coeff_zero_eq_eval_zero])
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨![q, w 1], ?_⟩
      funext i
      fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hq]
  obtain ⟨A, B, hA, hB, c, hc, heq⟩ := h M hM_inj hM_range
  obtain ⟨a, ha_u, hAdet⟩ := Polynomial.isUnit_iff.mp hA
  obtain ⟨b, hb_u, hBdet⟩ := Polynomial.isUnit_iff.mp hB
  have ha : a ≠ 0 := ha_u.ne_zero
  have hb : b ≠ 0 := hb_u.ne_zero
  have hdet := congrArg Matrix.det heq
  rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at hdet
  have hchart_det : ∀ (z : K) (N : Mat P), (chart z N).det = Polynomial.aeval z N.det := by
    intro z N
    simp [chart, Matrix.det_fin_two]
  rw [hchart_det, hchart_det, hchart_det] at hdet
  have hMdet : M.det = Polynomial.X := by simp [M, Matrix.det_fin_two]
  rw [hMdet, ← hAdet, ← hBdet] at hdet
  simp only [Polynomial.aeval_X, Polynomial.aeval_C] at hdet
  have hnum : c = algebraMap P K c.num / algebraMap P K c.denom := (RatFunc.num_div_denom c).symm
  have hden0 : c.denom ≠ 0 := RatFunc.denom_ne_zero c
  have hden0K : algebraMap P K c.denom ≠ 0 := by
    intro h0
    exact hden0 (IsFractionRing.injective P K (by simpa using h0))
  rw [hnum, div_pow] at hdet
  have hmul := congrArg (fun x : K => x * (algebraMap P K c.denom) ^ 2) hdet
  have hdiv : (algebraMap P K c.num) ^ 2 / (algebraMap P K c.denom) ^ 2 *
      algebraMap ℂ K b * (algebraMap P K c.denom) ^ 2 =
      (algebraMap P K c.num) ^ 2 * algebraMap ℂ K b := by
    field_simp [hden0K]
  rw [hdiv] at hmul
  have hX : RatFunc.X = algebraMap P K Polynomial.X := rfl
  have hC : ∀ z : ℂ, algebraMap ℂ K z = algebraMap P K (Polynomial.C z) := fun _ => rfl
  rw [hX, hC a, hC b] at hmul
  have hpoly : Polynomial.X * Polynomial.C a * c.denom ^ 2 = c.num ^ 2 * Polynomial.C b := by
    apply IsFractionRing.injective P K
    simp only [map_mul, map_pow]
    linear_combination hmul
  have hnum0 : c.num ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), zero_mul] at hpoly
    have hne : Polynomial.X * Polynomial.C a * c.denom ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (Polynomial.C_ne_zero.mpr ha))
        (pow_ne_zero 2 hden0)
    exact hne hpoly
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_mul (mul_ne_zero Polynomial.X_ne_zero (Polynomial.C_ne_zero.mpr ha))
        (pow_ne_zero 2 hden0),
      Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.C_ne_zero.mpr ha),
      Polynomial.natDegree_mul (pow_ne_zero 2 hnum0) (Polynomial.C_ne_zero.mpr hb),
      Polynomial.natDegree_X, Polynomial.natDegree_C, Polynomial.natDegree_C,
      Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hdeg
  omega
