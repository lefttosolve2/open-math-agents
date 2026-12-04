import OMAStatements.S_mo_53065

namespace OMA.X_mo_53065
open MvPolynomial

noncomputable def s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

lemma s2_mul : s2 * s2 = 2 := by
  unfold s2; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma s2_ne : s2 ≠ 0 := by
  intro h; have := s2_mul; rw [h] at this; norm_num at this

noncomputable def ι : (Zsqrtd 2) →+* ℂ := Zsqrtd.lift ⟨s2, by rw [s2_mul]; norm_num⟩

lemma ι_inj : Function.Injective ι := by
  apply Zsqrtd.lift_injective
  intro n h
  have h1 : n ≤ 1 := by nlinarith
  have h2 : -1 ≤ n := by nlinarith
  interval_cases n <;> omega

lemma ι_sqrtd : ι Zsqrtd.sqrtd = s2 := by simp [ι]

lemma intZ : Algebra.IsIntegral ℤ (Zsqrtd 2) := ⟨fun x => by
  have hs : IsIntegral ℤ (Zsqrtd.sqrtd : (Zsqrtd 2)) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, Polynomial.monic_X_pow_sub_C 2 (by norm_num), ?_⟩
    simp [pow_two, Zsqrtd.dmuld]
  have : x = algebraMap ℤ (Zsqrtd 2) x.re + algebraMap ℤ (Zsqrtd 2) x.im * Zsqrtd.sqrtd := by
    ext <;> simp
  rw [this]
  exact isIntegral_algebraMap.add (isIntegral_algebraMap.mul hs)⟩

/-- Transcendence of `-(s2 * r / 4)` over `(Zsqrtd 2)`, in evaluation form. -/
lemma eval_ne (r : ℂ) (hr : Transcendental ℚ r) (L : MvPolynomial (Fin 1) (Zsqrtd 2)) (hL : L ≠ 0) :
    eval₂ ι (fun _ => -(s2 * r / 4)) L ≠ 0 := by
  let _ : Algebra (Zsqrtd 2) ℂ := ι.toAlgebra
  have _ := intZ
  have _ : NoZeroDivisors (Zsqrtd 2) := ι_inj.noZeroDivisors ι (map_zero ι) (map_mul ι)
  have h2s : (2 * Zsqrtd.sqrtd : Zsqrtd 2) ≠ 0 := by
    intro h; have := congrArg Zsqrtd.im h; simp at this
  have t1 : Transcendental ℚ (Polynomial.aeval r (Polynomial.C (-1/8 : ℚ) * Polynomial.X)) :=
    hr.aeval _ (by rw [Polynomial.natDegree_C_mul_X _ (by norm_num)]; norm_num)
      (by rw [Polynomial.leadingCoeff_C_mul_X]; exact mem_nonZeroDivisors_of_ne_zero (by norm_num))
  have t2 : Transcendental ℤ (Polynomial.aeval r (Polynomial.C (-1/8 : ℚ) * Polynomial.X)) :=
    t1.restrictScalars (algebraMap ℤ ℚ).injective_int
  have t3 : Transcendental (Zsqrtd 2) (Polynomial.aeval r (Polynomial.C (-1/8 : ℚ) * Polynomial.X)) :=
    t2.extendScalars_of_isIntegral (Zsqrtd 2)
  have t4 := t3.aeval (Polynomial.C (2 * (Zsqrtd.sqrtd : Zsqrtd 2)) * Polynomial.X)
    (by rw [Polynomial.natDegree_C_mul_X _ h2s]; norm_num)
    (by rw [Polynomial.leadingCoeff_C_mul_X]; exact mem_nonZeroDivisors_of_ne_zero h2s)
  have e : Polynomial.aeval (Polynomial.aeval r (Polynomial.C (-1/8 : ℚ) * Polynomial.X))
      (Polynomial.C (2 * (Zsqrtd.sqrtd : Zsqrtd 2)) * Polynomial.X) = -(s2 * r / 4) := by
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [RingHom.algebraMap_toAlgebra, ι_sqrtd, map_ofNat]
    simp; ring
  rw [e] at t4
  have ai : AlgebraicIndependent (Zsqrtd 2) (fun _ : Fin 1 => -(s2 * r / 4)) :=
    algebraicIndependent_unique_type_iff.mpr t4
  intro h0
  apply hL
  apply ai
  rw [map_zero]
  exact h0


noncomputable def vP : Fin 2 → MvPolynomial (Fin 2) (Zsqrtd 2) :=
  ![X 0 + X 1, C (Zsqrtd.sqrtd : Zsqrtd 2) * (X 0 - X 1)]

noncomputable def P : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) (Zsqrtd 2) := aeval vP

lemma fact1 (r : ℂ) (h : MvPolynomial (Fin 2) ℤ) :
    eval₂ (Int.castRingHom (Polynomial ℂ))
      ![Polynomial.X, Polynomial.C s2 * Polynomial.X + Polynomial.C r] h =
    eval₂ (Polynomial.C.comp ι) ![Polynomial.X + Polynomial.C (s2 * r / 4),
      Polynomial.C (-(s2 * r / 4))] (P h) := by
  induction h using MvPolynomial.induction_on with
  | C n =>
    rw [eval₂_C, P, aeval_C, eq_intCast (algebraMap ℤ (MvPolynomial (Fin 2) (Zsqrtd 2))),
      ← map_intCast (C : Zsqrtd 2 →+* MvPolynomial (Fin 2) (Zsqrtd 2)), eval₂_C]; simp
  | add p q hp hq => rw [eval₂_add, hp, hq, map_add, eval₂_add]
  | mul_X p i hp =>
    rw [eval₂_mul, hp, map_mul, eval₂_mul, eval₂_X]
    congr 1
    fin_cases i
    · simp [P, vP]
    · simp [P, vP, ι_sqrtd]
      have hc : (Polynomial.C r : Polynomial ℂ) = Polynomial.C s2 * Polynomial.C (s2 * r / 4) +
          Polynomial.C s2 * Polynomial.C (s2 * r / 4) := by
        rw [← Polynomial.C_mul, ← Polynomial.C_add]; congr 1
        linear_combination (-(r / 2)) * s2_mul
      rw [hc]; ring

lemma DL (Q : MvPolynomial (Fin 2) (Zsqrtd 2)) (z y : ℂ)
    (hy : ∀ L : MvPolynomial (Fin 1) (Zsqrtd 2), L ≠ 0 → eval₂ ι (fun _ => y) L ≠ 0) :
    degreeOf 0 Q ≤ (eval₂ (Polynomial.C.comp ι)
      ![Polynomial.X + Polynomial.C z, Polynomial.C y] Q).natDegree := by
  set ψ : MvPolynomial (Fin 1) (Zsqrtd 2) →+* ℂ := eval₂Hom ι (fun _ => y) with hψ
  have key : ∀ Q : MvPolynomial (Fin 2) (Zsqrtd 2), eval₂ (Polynomial.C.comp ι)
      ![Polynomial.X + Polynomial.C z, Polynomial.C y] Q =
      (Polynomial.map ψ (finSuccEquiv (Zsqrtd 2) 1 Q)).comp (Polynomial.X + Polynomial.C z) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [ψ, finSuccEquiv_apply]
    | add p q hp hq => rw [eval₂_add, hp, hq, map_add, Polynomial.map_add, Polynomial.add_comp]
    | mul_X p i hp =>
      rw [eval₂_mul, hp, map_mul, Polynomial.map_mul, Polynomial.mul_comp, eval₂_X]
      congr 1
      fin_cases i
      · simp [finSuccEquiv_X_zero]
      · show _ = (Polynomial.map ψ (finSuccEquiv (Zsqrtd 2) 1 (X (Fin.succ 0)))).comp _
        rw [finSuccEquiv_X_succ]; simp [ψ]
  rw [key]
  by_cases hQ : Q = 0
  · subst hQ; simp
  have hF : finSuccEquiv (Zsqrtd 2) 1 Q ≠ 0 := by
    intro h; apply hQ; exact (finSuccEquiv (Zsqrtd 2) 1).injective (by rw [h, map_zero])
  have hlc : ψ (finSuccEquiv (Zsqrtd 2) 1 Q).leadingCoeff ≠ 0 :=
    hy _ (Polynomial.leadingCoeff_ne_zero.mpr hF)
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_map_of_leadingCoeff_ne_zero ψ hlc,
    Polynomial.natDegree_X_add_C, mul_one, natDegree_finSuccEquiv]

lemma star_sqrtd : star (Zsqrtd.sqrtd : Zsqrtd 2) = -Zsqrtd.sqrtd := by
  ext <;> simp

lemma sym (h : MvPolynomial (Fin 2) ℤ) :
    map (starRingEnd (Zsqrtd 2)) (P h) = rename (Equiv.swap (0 : Fin 2) 1) (P h) := by
  induction h using MvPolynomial.induction_on with
  | C n => simp [P]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases i
    · simp [P, vP]; ring
    · simp [P, vP, starRingEnd_apply, star_sqrtd]; ring

lemma deg1 (Q : MvPolynomial (Fin 2) (Zsqrtd 2)) :
    degreeOf 1 Q = degreeOf 0 (rename (Equiv.swap (0 : Fin 2) 1) Q) := by
  rw [← degreeOf_rename_of_injective (Equiv.swap (0 : Fin 2) 1).injective 1]
  simp

lemma deg_map (Q : MvPolynomial (Fin 2) (Zsqrtd 2)) :
    degreeOf 0 (map (starRingEnd (Zsqrtd 2)) Q) = degreeOf 0 Q := by
  classical
  rw [degreeOf_def, degreeOf_def, degrees_map_of_injective _ star_injective]

lemma tot_le {R : Type*} [CommRing R] (Q : MvPolynomial (Fin 2) R) :
    Q.totalDegree ≤ degreeOf 0 Q + degreeOf 1 Q := by
  apply Finset.sup_le
  intro m hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  exact add_le_add (monomial_le_degreeOf 0 hm) (monomial_le_degreeOf 1 hm)


noncomputable def gv : Fin 2 → MvPolynomial (Fin 2) ℂ :=
  ![C (1 / 2) * X 0 + C (1 / (2 * s2)) * X 1, C (1 / 2) * X 0 - C (1 / (2 * s2)) * X 1]

lemma invX (i : Fin 2) :
    aeval (R := ℂ) gv (map ι (P (X i))) = map (Int.castRingHom ℂ) (X i) := by
  rw [map_X]
  fin_cases i
  · simp only [P, aeval_X, vP, gv]
    simp
    rw [← add_mul, ← C_add]; norm_num
  · simp only [P, aeval_X, vP, gv]
    simp [ι_sqrtd]
    rw [show C s2 * (C s2⁻¹ * C 2⁻¹ * X 1 + C s2⁻¹ * C 2⁻¹ * X 1) =
        C (s2 * (s2⁻¹ * 2⁻¹) + s2 * (s2⁻¹ * 2⁻¹)) * (X 1 : MvPolynomial (Fin 2) ℂ) by
      simp only [C_add, C_mul]; ring]
    rw [show s2 * (s2⁻¹ * 2⁻¹) + s2 * (s2⁻¹ * 2⁻¹) = 1 by field_simp [s2_ne]; norm_num]
    simp

lemma inv (h : MvPolynomial (Fin 2) ℤ) :
    aeval (R := ℂ) gv (map ι (P h)) = map (Int.castRingHom ℂ) h := by
  induction h using MvPolynomial.induction_on with
  | C n =>
    rw [P, aeval_C, eq_intCast (algebraMap ℤ (MvPolynomial (Fin 2) (Zsqrtd 2))),
      ← map_intCast (C : Zsqrtd 2 →+* MvPolynomial (Fin 2) (Zsqrtd 2)), map_C, aeval_C, map_C]
    simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, invX, map_mul]

lemma td_aeval (Q : MvPolynomial (Fin 2) ℂ) (g : Fin 2 → MvPolynomial (Fin 2) ℂ)
    (hg : ∀ i, (g i).totalDegree ≤ 1) : (aeval g Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro m hm
  rw [aeval_monomial]
  apply (totalDegree_mul _ _).trans
  rw [algebraMap_eq, totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc ∑ i ∈ m.support, ((g i) ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i := by
        apply Finset.sum_le_sum
        intro i _
        apply (totalDegree_pow _ _).trans
        have := hg i
        nlinarith
    _ = m.sum (fun _ e => e) := rfl
    _ ≤ Q.totalDegree := le_totalDegree hm

lemma td_map (Q : MvPolynomial (Fin 2) (Zsqrtd 2)) : (map ι Q).totalDegree ≤ Q.totalDegree :=
  Finset.sup_mono (support_map_subset ι Q)

lemma td_int (h : MvPolynomial (Fin 2) ℤ) : (map (Int.castRingHom ℂ) h).totalDegree = h.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective _ (Int.castRingHom ℂ).injective_int]

lemma hg (i : Fin 2) : (gv i).totalDegree ≤ 1 := by
  have h1 : ∀ (a : ℂ) (j : Fin 2), (C a * X j : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := by
    intro a j
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, totalDegree_X]
  fin_cases i
  · exact (totalDegree_add _ _).trans (max_le (h1 _ _) (h1 _ _))
  · exact (totalDegree_sub _ _).trans (max_le (h1 _ _) (h1 _ _))

lemma deg_bound (r : ℂ) (hr : Transcendental ℚ r) (k : ℕ) (h : MvPolynomial (Fin 2) ℤ)
    (hh : h ∈ OMA.S_mo_53065.M_k r k) : h.totalDegree ≤ 2 * k := by
  have hd0 : degreeOf 0 (P h) ≤ k := by
    have := DL (P h) (s2 * r / 4) (-(s2 * r / 4)) (eval_ne r hr)
    rw [← fact1] at this
    exact this.trans hh
  have hd1 : degreeOf 1 (P h) ≤ k := by
    rw [deg1, ← sym, deg_map]; exact hd0
  have ht := (tot_le (P h)).trans (by omega : degreeOf 0 (P h) + degreeOf 1 (P h) ≤ 2 * k)
  calc h.totalDegree = (map (Int.castRingHom ℂ) h).totalDegree := (td_int h).symm
    _ = (aeval (R := ℂ) gv (map ι (P h))).totalDegree := by rw [inv]
    _ ≤ (map ι (P h)).totalDegree := td_aeval _ _ hg
    _ ≤ (P h).totalDegree := td_map _
    _ ≤ 2 * k := ht

end OMA.X_mo_53065

open OMA.X_mo_53065 in
theorem OMA.solution : type_of% @OMA.S_mo_53065.main := by
  intro r hr k
  set T := MvPolynomial.restrictTotalDegree (Fin 2) ℤ (2 * k)
  have hle : (OMA.S_mo_53065.M_k r k).toIntSubmodule ≤ T := fun h hh =>
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (deg_bound r hr k h hh)
  have hfg : ((OMA.S_mo_53065.M_k r k).toIntSubmodule.comap T.subtype).FG :=
    IsNoetherian.noetherian _
  have h2 := hfg.map T.subtype
  rw [Submodule.map_comap_subtype, inf_eq_right.mpr hle] at h2
  exact (Submodule.fg_iff_addSubgroup_fg _).mp h2
