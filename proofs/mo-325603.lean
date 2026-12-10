import OMAStatements.S_mo_325603

open MeasureTheory OMA.S_mo_325603

theorem OMA.solution : type_of% @OMA.S_mo_325603.main := by
  intro ι κ _ _ C
  have cube : ∀ (τ : Type) [Fintype τ] (x : τ → ℝ), (∀ i, |x i| ≤ 1) →
      x ∈ convexHull ℝ (Set.range fun a : τ → Bool => fun i => signValue (a i)) := by
    intro τ _ x hx
    have h1 : x ∈ (Set.univ : Set τ).pi (fun _ => convexHull ℝ ({-1, 1} : Set ℝ)) := by
      intro i _
      rw [convexHull_pair, segment_eq_Icc (by norm_num)]
      exact abs_le.mp (hx i)
    rw [← convexHull_pi] at h1
    refine convexHull_mono ?_ h1
    intro v hv
    refine ⟨fun i => decide (v i = 1), funext fun i => ?_⟩
    have h' : v i = -1 ∨ v i = 1 := by simpa using hv i (Set.mem_univ i)
    rcases h' with h | h <;> norm_num [signValue, h]
  have outer : ∀ (x : ι → ℝ) (y : κ → ℝ), (∀ i, |x i| ≤ 1) → (∀ j, |y j| ≤ 1) →
      (fun ij : ι × κ => x ij.1 * y ij.2) ∈ convexHull ℝ (signProducts ι κ) := by
    intro x y hx hy
    obtain ⟨I, _, w, z, hw0, hw1, hz, hxs⟩ := mem_convexHull_iff_exists_fintype.mp (cube ι x hx)
    obtain ⟨J, _, u, t, hu0, hu1, ht, hyt⟩ := mem_convexHull_iff_exists_fintype.mp (cube κ y hy)
    refine mem_convexHull_of_exists_fintype (fun p : I × J => w p.1 * u p.2)
      (fun p ij => z p.1 ij.1 * t p.2 ij.2) (fun p => mul_nonneg (hw0 _) (hu0 _)) ?_ ?_ ?_
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hu1, mul_one, hw1]
    · rintro ⟨k, l⟩
      obtain ⟨a, ha⟩ := hz k
      obtain ⟨b, hb⟩ := ht l
      refine ⟨(a, b), ?_⟩
      rw [← ha, ← hb]
    · funext ij
      have ex : x ij.1 = ∑ k, w k * z k ij.1 := by
        rw [← hxs, Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
      have ey : y ij.2 = ∑ l, u l * t l ij.2 := by
        rw [← hyt, Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
      rw [ex, ey, Finset.sum_mul_sum, Finset.sum_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  constructor
  · rintro ⟨Ω, m, μ, hμ, X, Y, hXm, hYm, hX, hY, hC⟩
    let F : Ω → (ι × κ → ℝ) := fun ω ij => X ij.1 ω * Y ij.2 ω
    have hFi : ∀ ij, Integrable (fun ω => F ω ij) μ := by
      intro ij
      refine Integrable.of_bound ((hXm ij.1).mul (hYm ij.2)).aestronglyMeasurable 1
        (ae_of_all _ fun ω => ?_)
      show ‖X ij.1 ω * Y ij.2 ω‖ ≤ 1
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [hX ij.1 ω, hY ij.2 ω, abs_nonneg (X ij.1 ω), abs_nonneg (Y ij.2 ω)]
    have hCF : C = ∫ ω, F ω ∂μ := by
      funext ij
      rw [MeasureTheory.eval_integral hFi ij]
      obtain ⟨i, j⟩ := ij
      exact hC i j
    rw [hCF]
    have hS : (signProducts ι κ).Finite := Set.finite_range _
    exact Convex.integral_mem (convex_convexHull ℝ _) (hS.isClosed_convexHull (𝕜 := ℝ))
      (ae_of_all _ fun ω => outer _ _ (fun i => hX i ω) (fun j => hY j ω))
      (Integrable.of_eval hFi)
  · intro hCm
    obtain ⟨I, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hCm
    choose ab hab using hz
    letI mI : MeasurableSpace I := ⊤
    haveI : MeasurableSingletonClass I := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    let μ : Measure I := ∑ k, ENNReal.ofReal (w k) • Measure.dirac k
    have hprob : IsProbabilityMeasure μ := by
      constructor
      simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hw0 k), hw1, ENNReal.ofReal_one]
    have hint : ∀ f : I → ℝ, ∫ ω, f ω ∂μ = ∑ k, w k * f k := by
      intro f
      rw [integral_finsetSum_measure]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw0 k), smul_eq_mul]
      · intro k _
        exact (Integrable.of_finite : Integrable f (Measure.dirac k)).smul_measure
          ENNReal.ofReal_ne_top
    refine ⟨I, mI, μ, hprob, fun i ω => signValue ((ab ω).1 i),
      fun j ω => signValue ((ab ω).2 j), fun i => measurable_from_top,
      fun j => measurable_from_top, ?_, ?_, ?_⟩
    · intro i ω; simp only [signValue]; split_ifs <;> norm_num
    · intro j ω; simp only [signValue]; split_ifs <;> norm_num
    · intro i j
      rw [hint, ← hsum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← hab k]
