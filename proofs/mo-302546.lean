import OMAStatements.S_mo_302546
import Mathlib.Analysis.Normed.Group.Constructions

open OMA.S_mo_302546 MeasureTheory Filter Topology
namespace SystemLift
variable {d m k : ℕ} {P : Domain d}

lemma pairZero (g : OMA.S_mo_302546.Field P) : pair P 0 g = 0 := by
  simp [pair]

lemma zeroMean (i : Fin d) (u : W P) : D P i u ∈ Data P := by
  refine (u.property i 1 0 ?_).trans ?_
  · intro x
    exact hasDerivAt_const 0 (1 : ℝ)
  · rw [pairZero, neg_zero]

noncomputable def coordinate (t : Fin d) : C(Point d, ℝ) :=
  ⟨fun x => x t, continuous_apply t⟩

lemma coordinateTest (i t : Fin d) (x : Point d) :
    HasLineDerivAt ℝ (coordinate t) ((if i = t then (1 : C(Point d, ℝ)) else 0) x)
      x (Pi.single i 1) := by
  change HasDerivAt (fun r : ℝ => x t + r * ((Pi.single i 1 : Point d) t)) _ 0
  have h := (((hasDerivAt_id' (0 : ℝ)).mul_const ((Pi.single i 1 : Point d) t)).const_add (x t))
  by_cases hit : i = t
  · subst t
    simpa using h
  · simpa [hit, Ne.symm hit] using h

lemma firstMoment (i t : Fin d) (u : W P) :
    pair P (coordinate t) (D P i u) = if i = t then - pair P 1 u.val.1 else 0 := by
  refine (u.property i _ _ (coordinateTest i t)).trans ?_
  split
  · rfl
  · rw [pairZero, neg_zero]

-- A centered coordinate is a zero-mean datum of positive first moment.
lemma momentDatum (i : Fin d) (ho : P.Ω.Nonempty) :
    ∃ f : Data P, pair P (coordinate i) f.val ≠ 0 := by
  let μ := (volume : Measure (Point d)).restrict P.Ω
  have hf : volume P.Ω ≠ ⊤ := ne_of_lt
    (lt_of_le_of_lt (measure_mono subset_closure) P.bounded.measure_lt_top)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hf
  have hm : μ.real Set.univ ≠ 0 := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact (ENNReal.toReal_pos (P.opened.measure_pos volume ho).ne' hf).ne'
  let c := (∫ x, x i ∂μ) / μ.real Set.univ
  let g : Point d → ℝ := fun x => x i - c
  have hc : Continuous g := (continuous_apply i).sub continuous_const
  have hx : Integrable (fun x : Point d => x i) μ :=
    (continuous_apply i).continuousOn.integrableOn_of_subset_isCompact P.bounded
      P.opened.measurableSet subset_closure hf
  have h₀ : ∫ x, g x ∂μ = 0 := by
    dsimp only [g]
    rw [integral_sub hx (integrable_const _), integral_const, smul_eq_mul, mul_div_cancel₀ _ hm,
      sub_self]
  have hg : MemLp g P.q μ := by
    obtain ⟨K, hK⟩ := P.bounded.exists_bound_of_continuousOn hc.continuousOn
    apply MemLp.of_bound hc.aestronglyMeasurable K
    filter_upwards [ae_restrict_mem P.opened.measurableSet] with x h
    exact hK x (subset_closure h)
  have hp (φ : C(Point d, ℝ)) :
      pair P φ (hg.toLp g) = ∫ x, g x * φ x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x h
    rw [h]
  have hmem : hg.toLp g ∈ Data P := by
    apply LinearMap.mem_ker.mpr
    rw [hp]
    simpa using h₀
  refine ⟨⟨_, hmem⟩, ?_⟩
  change pair P (coordinate i) (hg.toLp g) ≠ 0
  rw [hp]
  intro h
  have h₁ : Integrable (fun x => g x * x i) μ :=
    (hc.mul (continuous_apply i)).continuousOn.integrableOn_of_subset_isCompact
      P.bounded P.opened.measurableSet subset_closure hf
  have h₂ : Integrable (fun x => g x * c) μ := (hg.integrable P.lower.le).mul_const c
  have hid : (fun x => g x ^ 2) = (fun x => g x * x i - g x * c) := by
    funext x
    rw [← mul_sub, sq]
  have hav : ∫ x, g x ^ 2 ∂μ = 0 := by
    change (∫ x, g x * x i ∂μ) = 0 at h
    rw [hid, integral_sub h₁ h₂, integral_mul_const, h₀, h, zero_mul, sub_zero]
  have hint : Integrable (fun x => g x ^ 2) μ := by rw [hid]; exact h₁.sub h₂
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (g x)) hint).mp hav
  have hs := Measure.eqOn_open_of_ae_eq hz P.opened (hc.pow 2).continuousOn
    continuous_zero.continuousOn
  obtain ⟨x, hxo⟩ := ho
  have he : ⇑(coordinate i) =ᶠ[𝓝 x] fun _ => c := by
    filter_upwards [P.opened.mem_nhds hxo] with y hy
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hs hy))
  have hconst : HasLineDerivAt ℝ (fun _ : Point d => c) 0 x (Pi.single i 1) :=
    hasDerivAt_const 0 c
  have heq := (coordinateTest i i x).unique (hconst.congr_of_eventuallyEq he)
  simp at heq

-- The scalar right inverse itself supplies a field of unit integral.
lemma unitIntegral (i : Fin d) (ho : P.Ω.Nonempty) {C : ℝ} (hB : ScalarLift P C) :
    ∃ w : W P, pair P 1 w.val.1 = 1 := by
  obtain ⟨f, hf⟩ := momentDatum i ho
  obtain ⟨B, h⟩ := hB
  rw [← (h f).1] at hf
  simp [map_sum, firstMoment] at hf
  let w := B i f
  refine ⟨(pair P 1 w.val.1)⁻¹ • w, ?_⟩
  change pair P 1 ((pair P 1 w.val.1)⁻¹ • w.val.1) = 1
  rw [map_smul, smul_eq_mul]
  exact inv_mul_cancel₀ hf

lemma outputMoment (A : ArrayA m d k) (u : Fin k → W P) (a : Fin m) (t : Fin d) :
    pair P (coordinate t) (system P A u a) =
      -(∑ j, A (a,t) j * pair P 1 (u j).val.1) := by
  simp only [system, map_sum, map_smul, firstMoment, smul_eq_mul, mul_ite,
    mul_zero, mul_neg, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_neg_distrib]
  simp

lemma necessary (A : ArrayA m d k) (h : Solvable P A)
    (w : W P) (hw : pair P 1 w.val.1 = 1) : ∃ R, RightInverse A R := by
  let test : Rows m d → Fin m → Data P := fun p a =>
    if a = p.1 then ⟨D P p.2 w, zeroMean _ w⟩ else 0
  choose u hu using fun p => h (test p)
  refine ⟨fun p j => pair P 1 (u p j).val.1, ?_⟩
  intro p t
  have hm := outputMoment A (u p) t.1 t.2
  rw [hu] at hm
  apply neg_injective
  rw [← hm]
  by_cases ha : t.1 = p.1
  · by_cases hi : t.2 = p.2
    · simp [test, firstMoment, hw, Prod.ext ha hi]
    · have ht : t ≠ p := fun htp => hi (congrArg Prod.snd htp)
      simp [test, ha, firstMoment, Ne.symm hi, ht]
  · have ht : t ≠ p := fun htp => ha (congrArg Prod.fst htp)
    simp [test, ha, ht]
-- Use the p-th column of the coefficient right inverse on the
-- p.2-th component of the scalar lift of the p.1-th datum.
noncomputable def assemble (R : ArrayA m d k) (B : Fin d → (Data P →ₗ[ℝ] W P))
    (j : Fin k) : (Fin m → Data P) →ₗ[ℝ] W P :=
  ∑ p : Rows m d, R p j • (B p.2).comp (LinearMap.proj p.1)

lemma assembleApply (R : ArrayA m d k) (B : Fin d → (Data P →ₗ[ℝ] W P))
    (j : Fin k) (f : Fin m → Data P) :
    assemble R B j f = ∑ p : Rows m d, R p j • B p.2 (f p.1) := by
  simp [assemble, LinearMap.sum_apply]

lemma component (A R : ArrayA m d k) (hR : RightInverse A R)
    (B : Fin d → (Data P →ₗ[ℝ] W P)) (f : Fin m → Data P) (a : Fin m) (i : Fin d) :
    (∑ j, A (a,i) j • D P i (assemble R B j f)) = D P i (B i (f a)) := by
  simp only [assembleApply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  unfold RightInverse at hR
  simp_rw [← Finset.sum_smul, hR]
  simp

lemma sufficient (A R : ArrayA m d k) (hR : RightInverse A R)
    {C : ℝ} (hC : 0 ≤ C) (hB : ScalarLift P C) : Lift P A R C := by
  obtain ⟨B, hb⟩ := hB
  refine ⟨assemble R B, fun f => ⟨?_, ?_⟩⟩
  · intro a
    unfold system
    simp_rw [component A R hR B f]
    exact (hb _).1
  · intro j t
    rw [assembleApply, map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p _
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact ((hb _).2 _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm f _) hC)

end SystemLift

theorem OMA.solution : type_of% @OMA.S_mo_302546.main := by
  rintro d m k hd P ho C hC hB A
  obtain ⟨w, hw⟩ := SystemLift.unitIntegral ⟨0, by omega⟩ ho hB
  refine ⟨⟨fun h => SystemLift.necessary A h w hw, ?_⟩,
    fun R hR => SystemLift.sufficient A R hR hC hB⟩
  rintro ⟨R, hR⟩ f
  obtain ⟨S, hs⟩ := SystemLift.sufficient A R hR hC hB
  exact ⟨fun j => S j f, (hs f).1⟩




