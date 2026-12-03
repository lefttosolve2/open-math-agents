import OMAStatements.S_mo_325603

namespace OMA.X_mo_325603

open OMA.S_mo_325603 MeasureTheory

private noncomputable def bitMass (x : ℝ) (b : Bool) : ℝ :=
  (1 + signValue b * x) / 2

private theorem bitMass_nonneg {x : ℝ} (hx : |x| ≤ 1) (b : Bool) : 0 ≤ bitMass x b := by
  have hx' := abs_le.mp hx
  cases b <;> simp [bitMass, signValue] <;> linarith

private theorem bitMass_sum (x : ℝ) : ∑ b, bitMass x b = 1 := by
  rw [Fintype.sum_bool]
  simp [bitMass, signValue]
  ring

private theorem bitMass_signed_sum (x : ℝ) : ∑ b, bitMass x b * signValue b = x := by
  rw [Fintype.sum_bool]
  simp [bitMass, signValue]
  ring

private theorem abs_sign_le (b : Bool) : |signValue b| ≤ 1 := by
  cases b <;> simp [signValue]

private noncomputable def weights {ι : Type} [Fintype ι] (x : ι → ℝ) (a : ι → Bool) : ℝ :=
  ∏ i, bitMass (x i) (a i)

private theorem weights_sum {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    ∑ a, weights x a = 1 := by
  classical
  simpa only [weights, bitMass_sum, Finset.prod_const_one] using
    (Fintype.prod_sum (fun i b => bitMass (x i) b)).symm

private theorem weights_signed_sum {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    ∑ a, weights x a * signValue (a i) = x i := by
  classical
  let f (j : ι) (b : Bool) := bitMass (x j) b * (if j = i then signValue b else 1)
  have hp (a : ι → Bool) : (∏ j, f j (a j)) = weights x a * signValue (a i) := by
    simp only [f, weights, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_congr rfl (fun a _ => hp a), ← Fintype.prod_sum]
  have hs (j : ι) : (∑ b, f j b) = if j = i then x j else 1 := by
    by_cases hj : j = i
    · simp only [f, hj, if_true, bitMass_signed_sum]
    · simp only [f, hj, if_false, mul_one, bitMass_sum]
  simp only [hs, Finset.prod_ite_eq', Finset.mem_univ, if_true]

private theorem outer_mem_hull {ι κ : Type} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1) :
    (fun ij : ι × κ => x ij.1 * y ij.2) ∈ convexHull ℝ (signProducts ι κ) := by
  classical
  let w := fun ab : (ι → Bool) × (κ → Bool) => weights x ab.1 * weights y ab.2
  let z := fun (ab : (ι → Bool) × (κ → Bool)) (ij : ι × κ) =>
    signValue (ab.1 ij.1) * signValue (ab.2 ij.2)
  refine mem_convexHull_of_exists_fintype w z (fun ab => ?_) ?_ (fun ab => ⟨ab, rfl⟩) ?_
  · exact mul_nonneg (Finset.prod_nonneg fun i _ => bitMass_nonneg (hx i) _)
      (Finset.prod_nonneg fun j _ => bitMass_nonneg (hy j) _)
  · simp [w, Fintype.sum_prod_type, ← Finset.mul_sum, weights_sum]
  · funext ij
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ ab, w ab * z ab ij = ∑ ab : (ι → Bool) × (κ → Bool),
          (weights x ab.1 * signValue (ab.1 ij.1)) *
            (weights y ab.2 * signValue (ab.2 ij.2)) := by
        apply Finset.sum_congr rfl
        intro ab _
        dsimp [w, z]
        ring
      _ = _ := by
        simp [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, weights_signed_sum]

theorem solve : type_of% @OMA.S_mo_325603.main := by
  classical
  intro ι κ _ _ C
  constructor
  · rintro ⟨Ω, m, μ, hμ, X, Y, Xm, Ym, Xb, Yb, hC⟩
    let f (ω : Ω) (ij : ι × κ) := X ij.1 ω * Y ij.2 ω
    have hf (ij : ι × κ) : Integrable (fun ω => f ω ij) μ := by
      apply Integrable.of_mem_Icc (-1) 1 ((Xm ij.1).mul (Ym ij.2)).aemeasurable
      apply Filter.Eventually.of_forall
      intro ω
      apply abs_le.mp
      change |X ij.1 ω * Y ij.2 ω| ≤ 1
      rw [abs_mul]
      exact mul_le_one₀ (Xb ij.1 ω) (abs_nonneg _) (Yb ij.2 ω)
    have hfin : (signProducts ι κ).Finite := Set.finite_range _
    have hi := (convex_convexHull ℝ (signProducts ι κ)).integral_mem
      (hfin.isClosed_convexHull ℝ)
      (Filter.Eventually.of_forall (fun ω => outer_mem_hull (fun i => X i ω) (fun j => Y j ω)
        (fun i => Xb i ω) (fun j => Yb j ω))) (Integrable.of_eval hf)
    have heq : (∫ ω, f ω ∂μ) = C := by
      funext ij
      rw [eval_integral hf]
      exact (hC ij.1 ij.2).symm
    exact heq ▸ hi
  · intro h
    obtain ⟨Ω, instΩ, w, z, hw, hw', hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp h
    choose a ha using hz
    let : MeasurableSpace Ω := ⊤
    let : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
    let μ : Measure Ω := ∑ b, ENNReal.ofReal (w b) • Measure.dirac b
    have hμ : IsProbabilityMeasure μ := by
      constructor
      rw [Measure.finsetSum_apply]
      simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hw _), hw', ENNReal.ofReal_one]
    have int (f : Ω → ℝ) : ∫ b, f b ∂μ = ∑ b, w b * f b := by
      rw [integral_finsetSum_measure (fun b _ => (integrable_dirac (by simp)).smul_measure (by simp))]
      simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw _), smul_eq_mul]
    refine ⟨Ω, inferInstance, μ, hμ, fun i b => signValue ((a b).1 i),
      fun j b => signValue ((a b).2 j), fun _ => measurable_of_finite _,
      fun _ => measurable_of_finite _, ?_, ?_, ?_⟩
    · exact fun i b => abs_sign_le ((a b).1 i)
    · exact fun j b => abs_sign_le ((a b).2 j)
    · intro i j
      rw [int, ← hsum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro b _
      rw [← ha b]
      rfl

end OMA.X_mo_325603

theorem OMA.solution : type_of% @OMA.S_mo_325603.main :=
  OMA.X_mo_325603.solve
