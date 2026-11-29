import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4

open EuclideanGeometry
open scoped Matrix

private lemma coord_ext {x y : ℝ²} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

private lemma toEuclideanLin_ofLp (M : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ²) :
    WithLp.ofLp (Matrix.toEuclideanLin M x) = M *ᵥ WithLp.ofLp x := by
  rw [Matrix.piLp_ofLp_toEuclideanLin, Matrix.toLin'_apply]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4.H1 := by
  intro S
  classical
  set g1 : ℝ² × ℝ² → ℝ := fun pq => -((pq.1 - pq.2) 0) / ((pq.1 - pq.2) 1) with hg1
  set g2 : ℝ² × ℝ² → ℝ := fun pq => -((pq.1 - pq.2) 1) / ((pq.1 - pq.2) 0) with hg2
  set bad : Finset ℝ := ((S.product S).image g1 ∪ (S.product S).image g2) ∪ {0, 1, -1} with hbad
  set t : ℝ := bad.sum (fun x => |x|) + 1 with htdef
  have htbad : t ∉ bad := by
    intro hmem
    have hle : |t| ≤ bad.sum (fun x => |x|) :=
      Finset.single_le_sum (f := fun x : ℝ => |x|) (fun x _ => abs_nonneg x) hmem
    have hlt : bad.sum (fun x => |x|) < t := by
      rw [htdef]
      linarith
    have hge : t ≤ |t| := le_abs_self t
    linarith
  have ht1 : t ≠ 1 := by
    intro h
    apply htbad
    rw [hbad]
    simp [h]
  have ht0 : t ≠ 0 := by
    intro h
    apply htbad
    rw [hbad]
    simp [h]
  have htn : t ≠ -1 := by
    intro h
    apply htbad
    rw [hbad]
    simp [h]
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![1, t; t, 1] with hA
  have hdet : IsUnit A.det := by
    have hne : (1 : ℝ) - t * t ≠ 0 := by
      have hfac : (1 : ℝ) - t * t = (1 - t) * (1 + t) := by ring
      rw [hfac]
      exact mul_ne_zero (sub_ne_zero.mpr ht1.symm) (fun h => htn (by linarith))
    exact isUnit_iff_ne_zero.mpr (by simpa [hA, Matrix.det_fin_two] using hne)
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hA'A : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hleft : Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin A⁻¹ = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.id_apply,
      show (Matrix.toEuclideanLin A (Matrix.toEuclideanLin A⁻¹ x)) i =
        (A *ᵥ WithLp.ofLp (Matrix.toEuclideanLin A⁻¹ x)) i from
        congrFun (toEuclideanLin_ofLp A (Matrix.toEuclideanLin A⁻¹ x)) i]
    rw [toEuclideanLin_ofLp A⁻¹ x, Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
  have hright : Matrix.toEuclideanLin A⁻¹ ∘ₗ Matrix.toEuclideanLin A = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.id_apply,
      show (Matrix.toEuclideanLin A⁻¹ (Matrix.toEuclideanLin A x)) i =
        (A⁻¹ *ᵥ WithLp.ofLp (Matrix.toEuclideanLin A x)) i from
        congrFun (toEuclideanLin_ofLp A⁻¹ (Matrix.toEuclideanLin A x)) i]
    rw [toEuclideanLin_ofLp A x, Matrix.mulVec_mulVec, hA'A, Matrix.one_mulVec]
  set e : ℝ² ≃ₗ[ℝ] ℝ² :=
    LinearEquiv.ofLinear (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin A⁻¹) hleft hright
    with he
  have hcoord0 : ∀ x : ℝ², (e x) 0 = x 0 + t * x 1 := by
    intro x
    have hx : e x = Matrix.toEuclideanLin A x := by
      rw [he]
      exact LinearEquiv.ofLinear_apply _ _ x
    rw [hx, show (Matrix.toEuclideanLin A x) 0 = (A *ᵥ WithLp.ofLp x) 0 from
      congrFun (toEuclideanLin_ofLp A x) 0]
    simp [hA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcoord1 : ∀ x : ℝ², (e x) 1 = t * x 0 + x 1 := by
    intro x
    have hx : e x = Matrix.toEuclideanLin A x := by
      rw [he]
      exact LinearEquiv.ofLinear_apply _ _ x
    rw [hx, show (Matrix.toEuclideanLin A x) 1 = (A *ᵥ WithLp.ofLp x) 1 from
      congrFun (toEuclideanLin_ofLp A x) 1]
    simp [hA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨e, ?_⟩
  intro p hp q hq hpq
  have hv : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hmem1 : g1 (p, q) ∈ bad := by
    rw [hbad]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton]
    exact Or.inl (Or.inl ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)
  have hmem2 : g2 (p, q) ∈ bad := by
    rw [hbad]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton]
    exact Or.inl (Or.inr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)
  constructor
  · intro hc
    have hz : (p - q) 0 + t * (p - q) 1 = 0 := by
      have hsub : e (p - q) = e p - e q := map_sub e p q
      have h0 : (e (p - q)) 0 = 0 := by
        rw [hsub]
        simp [hc]
      rw [hcoord0] at h0
      linarith
    by_cases h1 : (p - q) 1 = 0
    · have h0 : (p - q) 0 = 0 := by
        rw [h1] at hz
        simpa using hz
      exact hv (coord_ext (by simpa using h0) (by simpa using h1))
    · have ht_eq : t = g1 (p, q) := by
        rw [hg1]
        rw [eq_div_iff h1]
        linarith
      exact htbad (by rw [ht_eq]; exact hmem1)
  · intro hc
    have hz : t * (p - q) 0 + (p - q) 1 = 0 := by
      have hsub : e (p - q) = e p - e q := map_sub e p q
      have h1 : (e (p - q)) 1 = 0 := by
        rw [hsub]
        simp [hc]
      rw [hcoord1] at h1
      linarith
    by_cases h0 : (p - q) 0 = 0
    · have h1 : (p - q) 1 = 0 := by
        rw [h0] at hz
        simpa using hz
      exact hv (coord_ext (by simpa using h0) (by simpa using h1))
    · have ht_eq : t = g2 (p, q) := by
        rw [hg2]
        rw [eq_div_iff h0]
        linarith
      exact htbad (by rw [ht_eq]; exact hmem2)
