import OMAStatements.S_mo_495234
import Mathlib

open MeasureTheory
open scoped ENNReal NNReal
open OMA.S_mo_495234

namespace OMA.X_mo_495234

theorem part1 (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) : wassersteinInfinity μ ν ≤ homeomorphismDistance μ ν := by
  unfold homeomorphismDistance
  refine le_iInf₂ (fun h hh => ?_)
  obtain ⟨-, hmap⟩ := hh
  unfold wassersteinInfinity
  let _ : MeasurableSpace (X × X) := borel (X × X)
  have : BorelSpace (X × X) := ⟨rfl⟩
  have hm : Measurable (fun x : X => (x, h x)) := (continuous_id.prodMk h.continuous).measurable
  refine iInf₂_le_of_le (μ.map fun x => (x, h x)) ⟨?_, ?_⟩ ?_
  · rw [Measure.map_map continuous_fst.measurable hm]; exact Measure.map_id
  · rw [Measure.map_map continuous_snd.measurable hm]; exact hmap
  · refine essSup_le_of_ae_le _ ?_ (by isBoundedDefault)
    show ∀ᵐ p ∂(μ.map fun x => (x, h x)), edist p.1 p.2 ≤ ⨆ x, edist (h x) x
    rw [ae_map_iff hm.aemeasurable]
    · exact Filter.Eventually.of_forall (fun x => by rw [edist_comm]; exact le_iSup (fun x => edist (h x) x) x)
    · exact (isClosed_le continuous_edist continuous_const).measurableSet


noncomputable def bb : ℂ := ⟨99/101, 20/101⟩

theorem norm_bb : ‖bb‖ = 1 := by
  rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]; simp [bb]; norm_num

noncomputable def xp (k : ℕ) : UnitCircle := ⟨Complex.I ^ k, by simp⟩
noncomputable def yp (k : ℕ) : UnitCircle := ⟨Complex.I ^ k * bb, by simp [norm_bb]⟩

noncomputable def rot : UnitCircle ≃ₜ UnitCircle where
  toFun z := ⟨Complex.I * z, by simp⟩
  invFun z := ⟨-Complex.I * z, by simp⟩
  left_inv z := by ext; simp [← mul_assoc]
  right_inv z := by ext; simp [← mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem rot_xp (k : ℕ) : rot (xp k) = xp (k + 1) := by
  ext; simp [rot, xp, pow_succ, mul_comm]
theorem rot_yp (k : ℕ) : rot (yp k) = yp (k + 1) := by
  ext; simp [rot, yp, pow_succ, mul_comm, mul_left_comm]
theorem xp4 : xp 4 = xp 0 := by ext; simp [xp, Complex.I_pow_four]
theorem yp4 : yp 4 = yp 0 := by ext; simp [yp, Complex.I_pow_four]

theorem dist_xy (k : ℕ) : edist (xp k) (yp k) ≤ ENNReal.ofReal (1/4) := by
  rw [edist_dist, Subtype.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  simp only [xp, yp, dist_eq_norm]
  rw [show Complex.I ^ k - Complex.I ^ k * bb = Complex.I ^ k * (1 - bb) by ring, norm_mul]
  simp only [norm_pow, Complex.norm_I, one_pow, one_mul]
  rw [Complex.norm_def, Real.sqrt_le_left (by norm_num), Complex.normSq_apply]
  simp [bb]; norm_num

theorem dist_x10 : ENNReal.ofReal 1 ≤ edist (xp 1) (xp 0) := by
  rw [edist_dist, Subtype.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  simp only [xp, dist_eq_norm, pow_one, pow_zero]
  rw [Complex.norm_def, Real.le_sqrt (by norm_num) (Complex.normSq_nonneg _), Complex.normSq_apply]
  simp


noncomputable def pt : Fin 8 → UnitCircle := ![xp 0, yp 0, xp 1, yp 1, xp 2, yp 2, xp 3, yp 3]

theorem pt_inj : Function.Injective pt := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [pt, xp, yp, bb, Subtype.ext_iff, Complex.ext_iff, pow_succ] <;> norm_num at h


noncomputable def ww : ℝ≥0∞ := 40⁻¹
def cm : Fin 8 → ℕ := ![1, 9, 2, 8, 3, 7, 4, 6]
def cn : Fin 8 → ℕ := ![4, 6, 1, 9, 2, 8, 3, 7]

noncomputable def mu : Measure UnitCircle := ∑ j, ((cm j : ℝ≥0∞) * ww) • Measure.dirac (pt j)
noncomputable def nu : Measure UnitCircle := ∑ j, ((cn j : ℝ≥0∞) * ww) • Measure.dirac (pt j)

theorem apply_sum (c : Fin 8 → ℕ) (s : Set UnitCircle) :
    (∑ j, ((c j : ℝ≥0∞) * ww) • Measure.dirac (pt j)) s =
      ∑ j, (c j : ℝ≥0∞) * ww * s.indicator 1 (pt j) := by
  simp [Measure.coe_finset_sum, Finset.sum_apply, Measure.dirac_apply]

theorem apply_single (c : Fin 8 → ℕ) (j : Fin 8) :
    (∑ i, ((c i : ℝ≥0∞) * ww) • Measure.dirac (pt i)) {pt j} = (c j : ℝ≥0∞) * ww := by
  rw [apply_sum, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Set.indicator_apply, pt_inj.ne hb]
  · simp

theorem apply_out (c : Fin 8 → ℕ) (z : UnitCircle) (hz : ∀ j, pt j ≠ z) :
    (∑ i, ((c i : ℝ≥0∞) * ww) • Measure.dirac (pt i)) {z} = 0 := by
  rw [apply_sum]
  exact Finset.sum_eq_zero (fun j _ => by simp [Set.indicator_apply, hz j])

theorem ww_ne : ww ≠ 0 := by simp [ww]
theorem ww_top : ww ≠ ⊤ := by simp [ww]

theorem map_rot : mu.map rot = nu := by
  ext s hs
  rw [Measure.map_apply rot.measurable hs, mu, nu, apply_sum, apply_sum]
  have hi : ∀ x, (rot ⁻¹' s).indicator (1 : UnitCircle → ℝ≥0∞) x = s.indicator 1 (rot x) := by
    intro x; rfl
  simp only [Fin.sum_univ_eight, pt, cm, cn, hi]
  try simp only [Matrix.cons_val, rot_xp, rot_yp]
  norm_num
  rw [xp4, yp4]
  ring

theorem forced (h : UnitCircle ≃ₜ UnitCircle) (hmap : mu.map h = nu) : h (xp 0) = xp 1 := by
  have e : nu {h (xp 0)} = mu {xp 0} := by
    rw [← hmap, Measure.map_apply h.measurable (measurableSet_singleton _)]
    congr 1; ext y; simp [h.injective.eq_iff]
  have hx0 : mu {xp 0} = 1 * ww := by
    unfold mu; exact (apply_single cm 0).trans (by simp [cm])
  by_cases hz : ∃ j, pt j = h (xp 0)
  · obtain ⟨j, hj⟩ := hz
    rw [← hj] at e ⊢
    unfold nu at e
    rw [apply_single, hx0] at e
    have := (ENNReal.mul_left_inj ww_ne ww_top).1 e
    fin_cases j <;> simp_all [cn, pt]
  · push_neg at hz
    unfold nu at e
    rw [apply_out _ _ hz, hx0] at e
    exact absurd e (by rw [one_mul]; exact ww_ne.symm)


theorem ac_lemma (c d : Fin 8 → ℕ) (hd : ∀ j, d j ≠ 0) :
    (∑ j, ((c j : ℝ≥0∞) * ww) • Measure.dirac (pt j)) ≪
      (∑ j, ((d j : ℝ≥0∞) * ww) • Measure.dirac (pt j)) := by
  refine Measure.AbsolutelyContinuous.mk (fun s hs h0 => ?_)
  rw [apply_sum] at h0 ⊢
  rw [Finset.sum_eq_zero_iff] at h0
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have := h0 j (Finset.mem_univ _)
  rcases mul_eq_zero.1 this with h | h
  · exfalso; rcases mul_eq_zero.1 h with h' | h'
    · exact hd j (by exact_mod_cast h')
    · exact ww_ne h'
  · rw [h, mul_zero]

noncomputable def pp : Fin 12 → UnitCircle × UnitCircle :=
  ![(xp 0, xp 0), (yp 0, xp 0), (yp 0, yp 0), (xp 1, xp 1), (xp 1, yp 1), (yp 1, yp 1),
    (xp 2, xp 2), (xp 2, yp 2), (yp 2, yp 2), (xp 3, xp 3), (xp 3, yp 3), (yp 3, yp 3)]
def cp : Fin 12 → ℕ := ![1, 3, 6, 1, 1, 8, 2, 1, 7, 3, 1, 6]

theorem pp_close (j : Fin 12) : edist (pp j).1 (pp j).2 ≤ ENNReal.ofReal (1/4) := by
  have h0 : ∀ a : UnitCircle, edist a a ≤ ENNReal.ofReal (1/4) := fun a => by simp
  fin_cases j
  · exact h0 _
  · exact (edist_comm _ _).trans_le (dist_xy 0)
  · exact h0 _
  · exact h0 _
  · exact dist_xy 1
  · exact h0 _
  · exact h0 _
  · exact dist_xy 2
  · exact h0 _
  · exact h0 _
  · exact dist_xy 3
  · exact h0 _

theorem w_le : wassersteinInfinity mu nu ≤ ENNReal.ofReal (1/4) := by
  unfold wassersteinInfinity
  let _ : MeasurableSpace (UnitCircle × UnitCircle) := borel _
  have : BorelSpace (UnitCircle × UnitCircle) := ⟨rfl⟩
  let π : Measure (UnitCircle × UnitCircle) := ∑ j, ((cp j : ℝ≥0∞) * ww) • Measure.dirac (pp j)
  have hπ : ∀ t, MeasurableSet t → π t = ∑ j, (cp j : ℝ≥0∞) * ww * t.indicator 1 (pp j) := by
    intro t ht
    simp [π, Finset.sum_apply, Measure.dirac_apply' _ ht]
  clear_value π
  refine iInf₂_le_of_le π ⟨?_, ?_⟩ ?_
  · ext s hs
    rw [Measure.map_apply continuous_fst.measurable hs, hπ _ (continuous_fst.measurable hs), mu, apply_sum]
    have hf : ∀ a b : UnitCircle, (Prod.fst ⁻¹' s).indicator (1 : UnitCircle × UnitCircle → ℝ≥0∞) (a, b) = s.indicator 1 a :=
      fun _ _ => rfl
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [pp, cp, pt, cm, hf]
    ring
  · ext s hs
    rw [Measure.map_apply continuous_snd.measurable hs, hπ _ (continuous_snd.measurable hs), nu, apply_sum]
    have hf : ∀ a b : UnitCircle, (Prod.snd ⁻¹' s).indicator (1 : UnitCircle × UnitCircle → ℝ≥0∞) (a, b) = s.indicator 1 b :=
      fun _ _ => rfl
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [pp, cp, pt, cn, hf]
    ring
  · refine essSup_le_of_ae_le _ ?_ (by isBoundedDefault)
    show ∀ᵐ p ∂π, edist p.1 p.2 ≤ ENNReal.ofReal (1/4)
    rw [ae_iff, hπ]
    · refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [Set.indicator_of_notMem (show pp j ∉ {a : UnitCircle × UnitCircle |
        ¬ edist a.1 a.2 ≤ ENNReal.ofReal (1/4)} from fun h => h (pp_close j)), mul_zero]
    · exact (isOpen_lt (continuous_const : Continuous fun _ : UnitCircle × UnitCircle =>
        ENNReal.ofReal (1/4)) continuous_edist).measurableSet.congr
        (by ext p; simp only [Set.mem_setOf_eq, not_le])

theorem h_ge : ENNReal.ofReal 1 ≤ homeomorphismDistance mu nu := by
  unfold homeomorphismDistance
  refine le_iInf₂ (fun h hh => ?_)
  exact le_iSup_of_le (xp 0) (by rw [forced h hh.2]; exact dist_x10)

theorem part2 : ∃ γ μ ν : Measure UnitCircle, IsProbabilityMeasure γ ∧ inOrbit γ μ ∧ inOrbit γ ν ∧
      μ ≪ ν ∧ ν ≪ μ ∧ wassersteinInfinity μ ν < homeomorphismDistance μ ν := by
  refine ⟨mu, mu, nu, ⟨?_⟩, ⟨Homeomorph.refl _, ⟨Set.univ, isCompact_univ, fun _ _ => rfl⟩,
    Measure.map_id⟩, ⟨rot, ⟨Set.univ, isCompact_univ, fun x hx => absurd (Set.mem_univ x) hx⟩, map_rot⟩,
    ac_lemma _ _ (fun j => by fin_cases j <;> simp [cn]), ac_lemma _ _ (fun j => by fin_cases j <;> simp [cm]), ?_⟩
  · rw [mu, apply_sum]
    simp [Fin.sum_univ_eight, cm, ww]
    ring_nf
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  · calc wassersteinInfinity mu nu ≤ ENNReal.ofReal (1/4) := w_le
      _ < ENNReal.ofReal 1 := by rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num
      _ ≤ _ := h_ge

end OMA.X_mo_495234

open OMA.X_mo_495234 in
theorem OMA.solution : type_of% @OMA.S_mo_495234.main :=
  ⟨fun X _ _ _ _ μ ν _ _ _ => part1 X μ ν, part2⟩
