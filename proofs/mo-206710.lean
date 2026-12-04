import OMAStatements.S_mo_206710

namespace OMA.X_mo_206710

open MeasureTheory ProbabilityTheory Finset Real Set

private theorem gaussian_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : P.map X = gaussianReal 0 1) :
    HasSubgaussianMGF X 1 P := by
  constructor
  · intro t
    rw [← mgf_pos_iff, mgf_gaussianReal hX t]
    positivity
  · intro t
    rw [mgf_gaussianReal hX t]
    simp

theorem bound : type_of% @OMA.S_mo_206710.main := by
  intro Ω _ P _ n m X hX hInd v ε δ hε hδ hv
  by_cases hn : n = 0
  · subst n
    have he : {ω : Ω | δ ≤ Real.sqrt (∑ i : Fin 0, (∑ j : Fin m, X i j ω * v j)^2)} = ∅ := by
      ext ω
      simp [hδ.not_ge]
    rw [he]
    simp
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  let c (j : Fin m) : NNReal := ⟨(v j)^2, sq_nonneg _⟩
  let C : NNReal := ⟨ε^2, sq_nonneg _⟩
  let Y (i : Fin n) (ω : Ω) : ℝ := ∑ j, X i j ω * v j
  have hv' : (∑ j, (v j)^2) ≤ ε^2 := by
    have hnon : 0 ≤ ∑ j, (v j)^2 := sum_nonneg (fun _ _ ↦ sq_nonneg _)
    rw [← Real.sq_sqrt hnon]
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) hε.le).2 hv
  have hSub (i : Fin n) : HasSubgaussianMGF (Y i) C P := by
    have hi : iIndepFun (fun j : Fin m ↦ X i j) P :=
      hInd.precomp (g := fun j : Fin m ↦ (i, j)) (fun _ _ h ↦ congrArg Prod.snd h)
    have hMul : iIndepFun (fun j : Fin m ↦ fun ω ↦ v j * X i j ω) P :=
      hi.comp (fun j x ↦ v j * x) (fun j ↦ measurable_const.mul measurable_id)
    have h0 (j : Fin m) (hj : j ∈ (univ : Finset (Fin m))) :
        HasSubgaussianMGF (fun ω ↦ v j * X i j ω) (c j) P := by
      have hj := (gaussian_sub (hX i j)).const_mul (v j)
      change HasSubgaussianMGF (fun ω ↦ v j * X i j ω) (c j * (1 : NNReal)) P at hj
      have he : c j * (1 : NNReal) = c j := mul_one _
      exact he ▸ hj
    have h := HasSubgaussianMGF.sum_of_iIndepFun hMul h0
    have hY : HasSubgaussianMGF (Y i) (∑ j, c j) P := by
      simpa only [Y, mul_comm] using h
    refine ⟨hY.integrable_exp_mul, fun t ↦ (hY.mgf_le t).trans ?_⟩
    apply Real.exp_le_exp.2
    have hc : ((∑ j, c j : NNReal) : ℝ) ≤ (C : ℝ) := by
      calc
        _ = ∑ j, ((c j : NNReal) : ℝ) := NNReal.coe_sum _ _
        _ ≤ _ := hv'
    gcongr
  let t := δ / Real.sqrt (n : ℝ)
  have ht : 0 < t := div_pos hδ (Real.sqrt_pos.2 hnr)
  have ht2 : t ^ 2 = δ ^ 2 / n := by rw [show t = δ / Real.sqrt (n : ℝ) from rfl, div_pow, Real.sq_sqrt hnr.le]
  let A (i : Fin n) : Set Ω := {ω | t ≤ Y i ω} ∪ {ω | t ≤ -Y i ω}
  have hA (i : Fin n) : P.real (A i) ≤ 2 * Real.exp (-δ^2 / (2*n*ε^2)) := by
    have hp := (hSub i).measure_ge_le ht.le
    have hm := (hSub i).neg.measure_ge_le ht.le
    have he : -t ^ 2 / (2 * (C : ℝ)) = -δ^2 / (2*n*ε^2) := by
      rw [ht2]
      change -(δ ^ 2 / n) / (2 * ε ^ 2) = _
      field_simp [hnr.ne', hε.ne']
    rw [he] at hp hm
    calc
      _ ≤ P.real {ω | t ≤ Y i ω} + P.real {ω | t ≤ -Y i ω} :=
        measureReal_union_le _ _
      _ ≤ _ := by
        change P.real {ω | t ≤ -Y i ω} ≤ _ at hm
        linarith
  have hinc : {ω | δ ≤ Real.sqrt (∑ i, (Y i ω)^2)} ⊆ ⋃ i, A i := by
    intro ω hω
    by_contra! hnot
    have hi (i : Fin n) : |Y i ω| < t := by
      have hni : ω ∉ A i := fun h ↦ hnot (mem_iUnion.2 ⟨i, h⟩)
      have hp : ¬ t ≤ Y i ω := fun h ↦ hni (Or.inl h)
      have hm : ¬ t ≤ -Y i ω := fun h ↦ hni (Or.inr h)
      exact abs_lt.2 ⟨by linarith [lt_of_not_ge hm], lt_of_not_ge hp⟩
    have hs : (∑ i, (Y i ω)^2) < (∑ _i : Fin n, t^2) :=
      sum_lt_sum_of_nonempty ⟨⟨0, Nat.pos_of_ne_zero hn⟩, mem_univ _⟩
        (fun i _ ↦ by simpa [sq_abs] using
          (sq_lt_sq₀ (abs_nonneg (Y i ω)) ht.le).2 (hi i))
    have hsum : (∑ _i : Fin n, t^2) = δ^2 := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ht2]
      field_simp [hnr.ne']
    rw [hsum] at hs
    exact hs.not_ge ((Real.le_sqrt' hδ).1 hω)
  calc
    _ ≤ P.real (⋃ i, A i) := measureReal_mono hinc
    _ ≤ ∑ i, P.real (A i) := measureReal_iUnion_fintype_le A
    _ ≤ _ := by
      have h := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ ↦ hA i
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm (n : ℝ) 2] at h
      simpa only [mul_assoc] using h

end OMA.X_mo_206710

theorem OMA.solution : type_of% @OMA.S_mo_206710.main := OMA.X_mo_206710.bound
