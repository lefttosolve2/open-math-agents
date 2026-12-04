import OMAStatements.S_mo_486481

namespace OMA.S_mo_486481

open MeasureTheory Set
open scoped ENNReal

private def reflect (f : ℝ → ℝ) : ℝ → ℝ := fun x => f (-x)

private theorem volumeNeg :
    MeasurePreserving (fun x : ℝ => -x) volume volume :=
  Measure.measurePreserving_neg (volume : Measure ℝ)

private theorem reflect_involutive (f : ℝ → ℝ) : reflect (reflect f) = f := by
  funext x
  simp [reflect]

private theorem reflectDecomposition {f u v : ℝ → ℝ} (h : Decomposition f u v) :
    Decomposition (reflect f) (reflect u) (reflect v) := by
  refine ⟨h.1.comp_measurePreserving volumeNeg, h.2.1.comp_measurePreserving volumeNeg, ?_⟩
  filter_upwards [volumeNeg.quasiMeasurePreserving.ae h.2.2] with x hx
  simpa [reflect] using hx

private theorem reflect_eLpNorm (f : ℝ → ℝ) (p : ℝ≥0∞) (h : MemLp f p volume) :
    eLpNorm (reflect f) p volume = eLpNorm f p volume :=
  eLpNorm_comp_measurePreserving h.1 volumeNeg

private theorem peetreK_reflect (t : ℝ) (f : ℝ → ℝ) :
    peetreK t (reflect f) = peetreK t f := by
  unfold peetreK
  congr 1
  ext c
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨u, v, hd, rfl⟩
    have hr := reflectDecomposition hd
    rw [reflect_involutive] at hr
    exact ⟨reflect u, reflect v, hr, by
      rw [reflect_eLpNorm u 2 hd.1, reflect_eLpNorm v 4 hd.2.1]⟩
  · rintro ⟨u, v, hd, rfl⟩
    exact ⟨reflect u, reflect v, reflectDecomposition hd, by
      rw [reflect_eLpNorm u 2 hd.1, reflect_eLpNorm v 4 hd.2.1]⟩

private theorem reflect_interpolation {ρ : ℝ → ℝ} {a : ℝ≥0∞} {f : ℝ → ℝ}
    (h : InRealInterpolation ρ a f) : InRealInterpolation ρ a (reflect f) := by
  rcases h with ⟨⟨u, v, hd⟩, hnorm⟩
  exact ⟨⟨reflect u, reflect v, reflectDecomposition hd⟩, by
    simpa only [peetreK_reflect] using hnorm⟩

private noncomputable def witness : ℝ → ℝ :=
  (Ioi (1 : ℝ)).indicator (fun x => (Real.sqrt x)⁻¹)

private theorem witness_square {x : ℝ} (hx : x ∈ Ioi (1 : ℝ)) :
    witness x ^ 2 = x⁻¹ := by
  have hx' : (1 : ℝ) < x := hx
  rw [witness, indicator_of_mem hx, inv_pow, Real.sq_sqrt (by linarith)]

private theorem witness_mem : InMusielakOrlicz witness := by
  have hm : Measurable witness := by
    unfold witness
    exact (Real.continuous_sqrt.measurable.inv).indicator measurableSet_Ioi
  refine ⟨hm.aemeasurable, 1, by norm_num, ?_⟩
  have hp : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hi := (integrable_indicator_iff measurableSet_Ioi).2 hp
  refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · have hx' : (1 : ℝ) < x := hx
    have hx₀ : 0 ≤ x := by linarith
    have hxpos : 0 < x := by linarith
    change (Ioi (1 : ℝ)).indicator (fun y : ℝ => y ^ (-2 : ℝ)) x =
      young x (|witness x| / 1)
    rw [indicator_of_mem hx, young, if_pos hxpos, div_one, ← abs_pow,
      abs_of_nonneg (by positivity : 0 ≤ witness x ^ 4)]
    calc
      x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
        rw [Real.rpow_neg hx₀]
        norm_num
      _ = (x⁻¹) ^ 2 := (inv_pow x 2).symm
      _ = witness x ^ 4 := by rw [← witness_square hx]; ring
  · rw [indicator_of_notMem hx]
    simp [witness, hx, young]

private theorem reflect_witness_not_mem : ¬ InMusielakOrlicz (reflect witness) := by
  rintro ⟨_, c, hc, hi⟩
  have hp := (volumeNeg.integrable_comp_of_integrable hi).const_mul (c ^ 2)
  have hq : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioi (1 : ℝ)) := by
    refine hp.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx' : (1 : ℝ) < x := hx
    have hn : ¬ 0 < -x := by linarith
    have hx₀ : 0 ≤ x := by linarith
    change c ^ 2 * young (-x) (|witness (-(-x))| / c) = x ^ (-1 : ℝ)
    rw [neg_neg, young, if_neg hn, Real.rpow_neg hx₀, Real.rpow_one, div_pow,
      ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ witness x ^ 2)]
    rw [witness_square hx]
    field_simp [ne_of_gt hc]
  have hlt := (integrableOn_Ioi_rpow_iff (s := (-1 : ℝ)) zero_lt_one).mp hq
  exact (lt_irrefl (-1 : ℝ)) hlt

private theorem no_representation (ρ : ℝ → ℝ) (a : ℝ≥0∞) (_hρ : ∀ t > 0, 0 < ρ t) :
    ¬ ∀ f : ℝ → ℝ, InRealInterpolation ρ a f ↔ InMusielakOrlicz f := by
  intro h
  exact reflect_witness_not_mem ((h (reflect witness)).1
    (reflect_interpolation ((h witness).2 witness_mem)))

end OMA.S_mo_486481


theorem OMA.solution : type_of% @OMA.S_mo_486481.main := by
  intro ρ a hρ
  exact OMA.S_mo_486481.no_representation ρ a hρ
