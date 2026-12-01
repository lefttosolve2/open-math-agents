import OMAStatements.S_mo_124188

namespace OMA.Mo124188

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_124188
open scoped Topology ENNReal

/-- The sign of a fair coin. -/
def sgn (b : Bool) : ℂ := if b then 1 else -1

lemma measurable_sgn : Measurable sgn := measurable_of_countable _

/-- The fair coin. -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

lemma coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  cases b <;> simp [coin]

instance : IsProbabilityMeasure coin := ⟨by
  simp only [coin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

lemma coin_real (b : Bool) : coin.real {b} = 1 / 2 := by
  simp [Measure.real, coin_singleton]

/-- All eigenvalues of `M / √n` for sign matrices `M`. -/
def eig : Set ℂ := ⋃ n : ℕ, ⋃ s : Fin n → Fin n → Bool,
  {z | z ∈ (Matrix.charpoly (fun i j => sgn (s i j) / (Real.sqrt (n : ℝ) : ℂ))).roots}

lemma eig_countable : eig.Countable :=
  Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => (Multiset.finite_toSet _).countable

/-- Radii whose discs have total area `π / 4`. -/
noncomputable def rad (j : ℕ) : ℝ := Real.sqrt ((1 / 8) * (1 / 2) ^ j)

lemma rad_pos (j : ℕ) : 0 < rad j := Real.sqrt_pos.mpr (by positivity)

lemma volume_union_le (e : ℕ → ℂ) :
    volume (⋃ j, Metric.ball (e j) (rad j)) ≤ ENNReal.ofReal (1 / 4) * NNReal.pi := by
  calc volume (⋃ j, Metric.ball (e j) (rad j))
      ≤ ∑' j, volume (Metric.ball (e j) (rad j)) := measure_iUnion_le _
    _ = ∑' j : ℕ, ENNReal.ofReal ((1 / 8) * (1 / 2) ^ j) * NNReal.pi := by
        congr 1; funext j
        rw [Complex.volume_ball, ← ENNReal.ofReal_pow (rad_pos j).le, rad,
          Real.sq_sqrt (by positivity)]
    _ = ENNReal.ofReal (∑' j : ℕ, (1 / 8) * (1 / 2 : ℝ) ^ j) * NNReal.pi := by
        rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
          ((summable_geometric_two).mul_left _)]
    _ = ENNReal.ofReal (1 / 4) * NNReal.pi := by
        rw [tsum_mul_left, tsum_geometric_two]; norm_num

end OMA.Mo124188

open OMA.Mo124188 Filter MeasureTheory ProbabilityTheory OMA.S_mo_124188 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124188.main) := by
  intro H
  obtain ⟨Ω, mΩ, P, B, hBm, hBlaw, hBind, hP⟩ := exists_iid (ℕ × ℕ) coin
  let X : ℕ × ℕ → Ω → ℂ := fun i ω => sgn (B i ω)
  have hXm : ∀ i, Measurable (X i) := fun i => measurable_sgn.comp (hBm i)
  have hXind : iIndepFun X P := hBind.comp (fun _ => sgn) (fun _ => measurable_sgn)
  have hXid : ∀ i, IdentDistrib (X i) (X (0, 0)) P P := fun i =>
    (IdentDistrib.mk (hBm i).aemeasurable (hBm (0, 0)).aemeasurable
      ((hBlaw i).map_eq.trans (hBlaw (0, 0)).map_eq.symm)).comp measurable_sgn
  have hmapC : ∀ g : Bool → ℂ,
      ∫ ω, g (B (0, 0) ω) ∂P = (1 / 2 : ℝ) • g true + (1 / 2 : ℝ) • g false := by
    intro g
    have h1 := integral_map (μ := P) (hBm (0, 0)).aemeasurable
      (f := g) (measurable_of_countable g).aestronglyMeasurable
    rw [(hBlaw (0, 0)).map_eq] at h1
    rw [← h1, integral_fintype Integrable.of_finite, Fintype.sum_bool, coin_real, coin_real]
  have hmapR : ∀ g : Bool → ℝ,
      ∫ ω, g (B (0, 0) ω) ∂P = (1 / 2 : ℝ) • g true + (1 / 2 : ℝ) • g false := by
    intro g
    have h1 := integral_map (μ := P) (hBm (0, 0)).aemeasurable
      (f := g) (measurable_of_countable g).aestronglyMeasurable
    rw [(hBlaw (0, 0)).map_eq] at h1
    rw [← h1, integral_fintype Integrable.of_finite, Fintype.sum_bool, coin_real, coin_real]
  have hmean : ∫ ω, X (0, 0) ω ∂P = 0 := by
    have h := hmapC sgn
    simp only [sgn, if_true, Bool.false_eq_true, if_false] at h
    show ∫ ω, sgn (B (0, 0) ω) ∂P = 0
    rw [show (fun ω => sgn (B (0, 0) ω)) = fun ω => sgn (B (0, 0) ω) from rfl]
    have h' := hmapC sgn
    rw [h']
    simp [sgn]
  have hvar : ∫ ω, ‖X (0, 0) ω‖ ^ 2 ∂P = 1 := by
    have h' := hmapR (fun b => ‖sgn b‖ ^ 2)
    show ∫ ω, ‖sgn (B (0, 0) ω)‖ ^ 2 ∂P = 1
    rw [h']
    simp [sgn]
    norm_num
  obtain ⟨e, he⟩ := Set.countable_iff_exists_subset_range.mp eig_countable
  let U : Set ℂ := ⋃ j, Metric.ball (e j) (rad j)
  let F : Set ℂ := Uᶜ
  have hF : IsClosed F := (isOpen_iUnion fun _ => Metric.isOpen_ball).isClosed_compl
  have hzero : ∀ (ω : Ω) (n : ℕ), spectralMass X n ω F = 0 := by
    let _ : DecidablePred (· ∈ F) := fun z => Classical.propDecidable _
    intro ω n
    unfold spectralMass
    simp only []
    rw [div_eq_zero_iff]
    left
    norm_cast
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro z hz hzF
    apply hzF
    have hze : z ∈ eig :=
      Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨fun i j => B (i.val, j.val) ω, hz⟩⟩
    obtain ⟨j, hj⟩ := he hze
    exact Set.mem_iUnion.mpr ⟨j, by rw [← hj]; exact Metric.mem_ball_self (rad_pos j)⟩
  have hvol : 0 < (volume (F ∩ Metric.closedBall (0 : ℂ) 1)).toReal := by
    have hU := volume_union_le e
    have hcb : volume (Metric.closedBall (0 : ℂ) 1) = NNReal.pi := by
      rw [Complex.volume_closedBall]; simp
    have hlt : volume U < volume (Metric.closedBall (0 : ℂ) 1) := by
      rw [hcb]
      calc volume U ≤ ENNReal.ofReal (1 / 4) * NNReal.pi := hU
        _ < 1 * NNReal.pi := by
          refine ENNReal.mul_lt_mul_left (by simpa using NNReal.pi_pos.ne') (by simp) ?_
          rw [ENNReal.ofReal_lt_one]; norm_num
        _ = NNReal.pi := one_mul _
    have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ (F ∩ Metric.closedBall (0 : ℂ) 1) ∪ U := by
      intro z hz
      by_cases hzU : z ∈ U
      · exact Or.inr hzU
      · exact Or.inl ⟨hzU, hz⟩
    have hle : volume (Metric.closedBall (0 : ℂ) 1) ≤
        volume (F ∩ Metric.closedBall (0 : ℂ) 1) + volume U :=
      (measure_mono (μ := (volume : Measure ℂ)) hsub).trans
        (measure_union_le (μ := (volume : Measure ℂ)) _ _)
    have hne : volume (F ∩ Metric.closedBall (0 : ℂ) 1) ≠ 0 := by
      intro h0
      rw [h0, zero_add] at hle
      exact absurd hle (not_le.mpr hlt)
    have hfin : volume (F ∩ Metric.closedBall (0 : ℂ) 1) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hcb]; simp)
        (measure_mono (μ := (volume : Measure ℂ)) Set.inter_subset_right)
    exact ENNReal.toReal_pos hne hfin
  have h := H Ω P X hXm hXind hXid hmean hvar F hF
  obtain ⟨ω, hω⟩ := h.exists
  have hconst : (fun n => spectralMass X n ω F) = fun _ => (0 : ℝ) := funext (hzero ω)
  rw [hconst] at hω
  have h0 := tendsto_nhds_unique tendsto_const_nhds hω
  have hpi : 0 < Real.pi := Real.pi_pos
  have : 0 < (volume (F ∩ Metric.closedBall (0 : ℂ) 1)).toReal / Real.pi := div_pos hvol hpi
  linarith
