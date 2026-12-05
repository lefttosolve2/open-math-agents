import OMAStatements.S_mo_272682
open OMA.S_mo_272682
open MeasureTheory ProbabilityTheory Set
namespace OMAAux_S_mo_272682
open MeasureTheory ProbabilityTheory Set
theorem main_aux :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (B : Fin m → ℝ → Ω → ℝ) (w : Fin m → ℝ → ℝ)
    (hmeas : ∀ i t, Measurable (B i t))
    (hmarg : ∀ i t, t ∈ Icc (0 : ℝ) 1 →
      P.map (B i t) = gaussianReal 0 (Real.toNNReal (t * (1 - t))))
    (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1),
    (let X (r : ℝ) (ω : Ω) := ∑ i, w i r * B i r ω
     (∫ ω, X s ω ∂P) = 0 ∧
      covariance (X s) (X t) P =
        ∑ i, ∑ j, w i s * w j t * covariance (B i s) (B j t) P ∧
      (iIndepFun (fun i ω => (B i s ω, B i t ω)) P →
        (∀ i, covariance (B i s) (B i t) P = min s t - s * t) →
        covariance (X s) (X t) P = (min s t - s * t) * ∑ i, w i s * w i t))  := by
  intro Ω _ P _ m B w hmeas hmarg s t hs ht X
  have hL : ∀ i r, r ∈ Icc (0:ℝ) 1 → MemLp (B i r) 2 P := by
    intro i r hr
    have h := memLp_id_gaussianReal' (μ := 0) (v := Real.toNNReal (r * (1 - r))) 2 (by norm_num)
    rw [← hmarg i r hr] at h
    exact h.comp_of_map (hmeas i r).aemeasurable
  have hint : ∀ i r, r ∈ Icc (0:ℝ) 1 → ∫ ω, B i r ω ∂P = 0 := by
    intro i r hr
    have h := integral_map (μ := P) (hmeas i r).aemeasurable (f := fun x : ℝ => x)
      aestronglyMeasurable_id
    rw [hmarg i r hr, integral_id_gaussianReal] at h
    exact h.symm
  have hLw : ∀ i r, r ∈ Icc (0:ℝ) 1 → MemLp (fun ω => w i r * B i r ω) 2 P :=
    fun i r hr => (hL i r hr).const_mul _
  have hcov : covariance (X s) (X t) P =
      ∑ i, ∑ j, w i s * w j t * covariance (B i s) (B j t) P := by
    show covariance (fun ω => ∑ i, w i s * B i s ω) (fun ω => ∑ i, w i t * B i t ω) P = _
    rw [covariance_fun_sum_fun_sum (fun i => hLw i s hs) (fun i => hLw i t ht)]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]
  refine ⟨?_, hcov, ?_⟩
  · show ∫ ω, ∑ i, w i s * B i s ω ∂P = 0
    rw [integral_finsetSum _ (fun i _ => (hLw i s hs).integrable one_le_two)]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [integral_const_mul, hint i s hs, mul_zero]
  · intro hind hdiag
    rw [hcov, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i]
    · rw [hdiag i]; ring
    · intro j _ hji
      have h : IndepFun (B i s) (B j t) P :=
        (hind.indepFun hji.symm).comp measurable_fst measurable_snd
      rw [h.covariance_eq_zero (hL i s hs) (hL j t ht), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
end OMAAux_S_mo_272682

theorem OMA.solution : type_of% @OMA.S_mo_272682.main := by exact @OMAAux_S_mo_272682.main_aux
