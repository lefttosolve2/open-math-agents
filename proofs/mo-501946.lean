import OMAStatements.S_mo_501946

open Matrix MeasureTheory Finset OMA.S_mo_501946

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_501946.main := by
  classical
  intro X _ _ _ _ μ _ m n u v u' v' hk
  let W := Submodule.span ℝ (Set.range u ∪ Set.range u')
  letI : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range u).union (Set.finite_range u'))
  let d := Module.finrank ℝ W
  let B : Module.Basis (Fin d) ℝ W := Module.finBasis ℝ W
  let U (i : Fin m) : W := ⟨u i,Submodule.subset_span (Or.inl (Set.mem_range_self i))⟩
  let U' (i : Fin n) : W := ⟨u' i,Submodule.subset_span (Or.inr (Set.mem_range_self i))⟩
  let F {p : ℕ} (s : Fin p → W) : Matrix (Fin d) (Fin p) ℝ :=
    fun i j => B.repr (s j) i
  let G {p : ℕ} (s : Fin p → C(X,ℝ)) : Matrix (Fin p) (Fin d) ℝ :=
    fun i j => ∫ x, s i x * (B j : C(X,ℝ)) x ∂μ
  have hInt {p : ℕ} (s : Fin p → C(X,ℝ)) (i : Fin p) (j : Fin d) :
      Integrable (fun x => s i x * (B j : C(X,ℝ)) x) μ := by
    apply ((s i).continuous.mul (B j : C(X,ℝ)).continuous).integrable_of_hasCompactSupport
    exact HasCompactSupport.of_compactSpace _
  have hB (z : W) (x : X) :
      (z : C(X,ℝ)) x = ∑ j, (B.repr z j) * (B j : C(X,ℝ)) x := by
    let L : W →ₗ[ℝ] ℝ := (ContinuousMap.evalCLM (R := ℝ) x).toLinearMap.comp W.subtype
    have hh := congrArg L (B.sum_repr z)
    rw [map_sum] at hh
    simp only [map_smul,smul_eq_mul] at hh
    exact hh.symm
  have hGF {p : ℕ} (s : Fin p → W) (t : Fin p → C(X,ℝ)) :
      (Matrix.of fun i j => ∫ x, t i x * (s j : C(X,ℝ)) x ∂μ) = G t * F s := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply,G,F]
    have he (x : X) : t i x * (s j : C(X,ℝ)) x =
        ∑ k, B.repr (s j) k * (t i x * (B k : C(X,ℝ)) x) := by
      rw [hB,mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    simp_rw [he]
    rw [integral_finsetSum _ (fun k _ => (hInt t i k).const_mul _)]
    simp only [integral_const_mul]
    apply sum_congr rfl
    intro k _
    exact mul_comm _ _
  have hFG {p : ℕ} (s : Fin p → W) (t : Fin p → C(X,ℝ)) (i j : Fin d) :
      (F s * G t) i j = ∫ x, (∑ k, B.repr (s k) i * t k x) * (B j : C(X,ℝ)) x ∂μ := by
    rw [Matrix.mul_apply]
    simp only [F,G,sum_mul,mul_assoc]
    rw [integral_finsetSum _ (fun k _ => (hInt t k j).const_mul _)]
    simp only [integral_const_mul]
  have hW (x : X) : (∑ j, v j x • U j) = ∑ j, v' j x • U' j := by
    apply Subtype.ext
    ext y
    let L : W →ₗ[ℝ] ℝ := (ContinuousMap.evalCLM (R := ℝ) y).toLinearMap.comp W.subtype
    change L (∑ j, v j x • U j) = L (∑ j, v' j x • U' j)
    simpa [L,U,U',smul_eq_mul,mul_comm] using hk x y
  have hEq (x : X) (i : Fin d) :
      (∑ j, B.repr (U j) i * v j x) = ∑ j, B.repr (U' j) i * v' j x := by
    have hh := congrArg (B.coord i) (hW x)
    simpa only [map_sum,map_smul,Module.Basis.coord_apply,smul_eq_mul,mul_comm] using hh
  have hFG' : F U * G v = F U' * G v' := by
    ext i j
    rw [hFG,hFG]
    simp_rw [hEq]
  change (1 + (Matrix.of fun i j => ∫ x, v i x * (U j : C(X,ℝ)) x ∂μ)).det =
    (1 + (Matrix.of fun i j => ∫ x, v' i x * (U' j : C(X,ℝ)) x ∂μ)).det
  rw [hGF,hGF,det_one_add_mul_comm (G v) (F U),det_one_add_mul_comm (G v') (F U'),hFG']
