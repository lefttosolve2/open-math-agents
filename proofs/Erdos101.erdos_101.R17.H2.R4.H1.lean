import OMAReductions.R_Erdos101_erdos_101_R17_H2_R4

/-!
# Proof of `Erdos101.erdos_101.R17.H2.R4.H1` (5-Point Conic Interpolation via Rank-Nullity)

We prove that through any five points `p : Fin 5 → ℝ²` there passes a nonzero real bivariate
polynomial `Q : MvPolynomial (Fin 2) ℝ` of total degree at most `2`:
1. Define the `ℝ`-linear evaluation map `T : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)` sending quadratic
   coefficients `(v 0, …, v 5)` to `(v 0 x_i² + v 1 x_i y_i + v 2 y_i² + v 3 x_i + v 4 y_i + v 5)`.
2. Since `Module.finrank ℝ (Fin 6 → ℝ) = 6 > 5 = Module.finrank ℝ (Fin 5 → ℝ)`, `T` cannot be
   injective (`LinearMap.finrank_le_finrank_of_injective`), yielding `v ≠ 0` with `T v = 0`.
3. Assemble `Q := ∑ j : Fin 6, MvPolynomial.monomial m_j (v j)` over the six distinct monomials
   `X₀², X₀ X₁, X₁², X₀, X₁, 1`. Non-vanishing follows by extracting the coefficient of the
   monomial `m_j` with `v j ≠ 0`, degree `≤ 2` holds termwise, and `eval ![p i 0, p i 1] Q = (T v) i = 0`.
-/

open EuclideanGeometry MvPolynomial

section FivePointConic

private lemma eval_map_exists_nonzero (p : Fin 5 → ℝ²) :
    ∃ v : Fin 6 → ℝ, v ≠ 0 ∧ ∀ i : Fin 5,
      v 0 * (p i 0) ^ 2 + v 1 * (p i 0) * (p i 1) + v 2 * (p i 1) ^ 2 +
      v 3 * (p i 0) + v 4 * (p i 1) + v 5 = 0 := by
  let T : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun v i =>
        v 0 * (p i 0) ^ 2 + v 1 * (p i 0) * (p i 1) + v 2 * (p i 1) ^ 2 +
        v 3 * (p i 0) + v 4 * (p i 1) + v 5
      map_add' := fun u w => by
        ext i; simp only [Pi.add_apply]; ring
      map_smul' := fun r v => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hnotinj : ¬ Function.Injective T := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp [Module.finrank_fin_fun] at hle
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨u, w, hTw, hne⟩
  refine ⟨u - w, sub_ne_zero.mpr hne, fun i => ?_⟩
  have hzero : T (u - w) = 0 := by rw [map_sub, hTw, sub_self]
  have hi := congrFun hzero i
  simpa [T] using hi

private lemma totalDegree_monomial_sum_le_two {m : Fin 2 →₀ ℕ} {c : ℝ}
    (hm : m 0 + m 1 ≤ 2) : (MvPolynomial.monomial m c).totalDegree ≤ 2 := by
  refine le_trans (MvPolynomial.totalDegree_monomial_le m c) ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  exact hm

end FivePointConic

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R17_H2_R4.H1 := by
  intro p
  obtain ⟨v, hv_ne, hv_eval⟩ := eval_map_exists_nonzero p
  let m0 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let m1 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let m2 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  let m3 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let m4 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let m5 : Fin 2 →₀ ℕ := 0
  let Q : MvPolynomial (Fin 2) ℝ :=
    monomial m0 (v 0) + monomial m1 (v 1) + monomial m2 (v 2) +
    monomial m3 (v 3) + monomial m4 (v 4) + monomial m5 (v 5)
  have hne01 : m0 ≠ m1 := by intro h; have := DFunLike.congr_fun h 0; simp [m0, m1] at this
  have hne02 : m0 ≠ m2 := by intro h; have := DFunLike.congr_fun h 0; simp [m0, m2] at this
  have hne03 : m0 ≠ m3 := by intro h; have := DFunLike.congr_fun h 0; simp [m0, m3] at this
  have hne04 : m0 ≠ m4 := by intro h; have := DFunLike.congr_fun h 0; simp [m0, m4] at this
  have hne05 : m0 ≠ m5 := by intro h; have := DFunLike.congr_fun h 0; simp [m0, m5] at this
  have hne12 : m1 ≠ m2 := by intro h; have := DFunLike.congr_fun h 0; simp [m1, m2] at this
  have hne13 : m1 ≠ m3 := by intro h; have := DFunLike.congr_fun h 1; simp [m1, m3] at this
  have hne14 : m1 ≠ m4 := by intro h; have := DFunLike.congr_fun h 0; simp [m1, m4] at this
  have hne15 : m1 ≠ m5 := by intro h; have := DFunLike.congr_fun h 0; simp [m1, m5] at this
  have hne23 : m2 ≠ m3 := by intro h; have := DFunLike.congr_fun h 1; simp [m2, m3] at this
  have hne24 : m2 ≠ m4 := by intro h; have := DFunLike.congr_fun h 1; simp [m2, m4] at this
  have hne25 : m2 ≠ m5 := by intro h; have := DFunLike.congr_fun h 1; simp [m2, m5] at this
  have hne34 : m3 ≠ m4 := by intro h; have := DFunLike.congr_fun h 0; simp [m3, m4] at this
  have hne35 : m3 ≠ m5 := by intro h; have := DFunLike.congr_fun h 0; simp [m3, m5] at this
  have hne45 : m4 ≠ m5 := by intro h; have := DFunLike.congr_fun h 1; simp [m4, m5] at this
  have hQne : Q ≠ 0 := by
    intro hQ0
    apply hv_ne
    ext j
    have hcoeff : ∀ m : Fin 2 →₀ ℕ, Q.coeff m = 0 := fun m => by rw [hQ0, MvPolynomial.coeff_zero]
    fin_cases j
    · have := hcoeff m0
      simpa [Q, MvPolynomial.coeff_monomial, hne01.symm, hne02.symm, hne03.symm,
        hne04.symm, hne05.symm] using this
    · have := hcoeff m1
      simpa [Q, MvPolynomial.coeff_monomial, hne01, hne12.symm, hne13.symm,
        hne14.symm, hne15.symm] using this
    · have := hcoeff m2
      simpa [Q, MvPolynomial.coeff_monomial, hne02, hne12, hne23.symm,
        hne24.symm, hne25.symm] using this
    · have := hcoeff m3
      simpa [Q, MvPolynomial.coeff_monomial, hne03, hne13, hne23,
        hne34.symm, hne35.symm] using this
    · have := hcoeff m4
      simpa [Q, MvPolynomial.coeff_monomial, hne04, hne14, hne24,
        hne34, hne45.symm] using this
    · have := hcoeff m5
      simpa [Q, MvPolynomial.coeff_monomial, hne05, hne15, hne25,
        hne35, hne45] using this
  have hQdeg : Q.totalDegree ≤ 2 := by
    have d0 : (monomial m0 (v 0)).totalDegree ≤ 2 :=
      totalDegree_monomial_sum_le_two (by simp [m0])
    have d1 : (monomial m1 (v 1)).totalDegree ≤ 2 :=
      totalDegree_monomial_sum_le_two (by simp [m1])
    have d2 : (monomial m2 (v 2)).totalDegree ≤ 2 :=
      totalDegree_monomial_sum_le_two (by simp [m2])
    have d3 : (monomial m3 (v 3)).totalDegree ≤ 2 :=
      totalDegree_monomial_sum_le_two (by simp [m3])
    have d4 : (monomial m4 (v 4)).totalDegree ≤ 2 :=
      totalDegree_monomial_sum_le_two (by simp [m4])
    have d5 : (monomial m5 (v 5)).totalDegree ≤ 2 :=
      totalDegree_monomial_sum_le_two (by simp [m5])
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ d5)
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ d4)
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ d3)
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ d2)
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le d0 d1)
  refine ⟨Q, hQne, hQdeg, fun i => ?_⟩
  have hm1_eval : MvPolynomial.eval ![p i 0, p i 1] (monomial m1 (v 1)) =
      v 1 * (p i 0) * (p i 1) := by
    rw [MvPolynomial.eval_monomial]
    have hprod : (Finsupp.prod m1 fun k e => (![p i 0, p i 1] k) ^ e) = p i 0 * p i 1 := by
      rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
      simp [m1]
    rw [hprod]
    ring
  have hm0_eval : MvPolynomial.eval ![p i 0, p i 1] (monomial m0 (v 0)) = v 0 * (p i 0) ^ 2 := by
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
    simp [m0]
  have hm2_eval : MvPolynomial.eval ![p i 0, p i 1] (monomial m2 (v 2)) = v 2 * (p i 1) ^ 2 := by
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
    simp [m2]
  have hm3_eval : MvPolynomial.eval ![p i 0, p i 1] (monomial m3 (v 3)) = v 3 * (p i 0) := by
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
    simp [m3]
  have hm4_eval : MvPolynomial.eval ![p i 0, p i 1] (monomial m4 (v 4)) = v 4 * (p i 1) := by
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
    simp [m4]
  have hm5_eval : MvPolynomial.eval ![p i 0, p i 1] (monomial m5 (v 5)) = v 5 := by
    simp [m5, MvPolynomial.eval_monomial]
  have hsum_eval : MvPolynomial.eval ![p i 0, p i 1] Q =
      v 0 * (p i 0) ^ 2 + v 1 * (p i 0) * (p i 1) + v 2 * (p i 1) ^ 2 +
      v 3 * (p i 0) + v 4 * (p i 1) + v 5 := by
    simp only [Q, map_add, hm0_eval, hm1_eval, hm2_eval, hm3_eval, hm4_eval, hm5_eval]
  rw [hsum_eval]
  exact hv_eval i
