import OMAStatements.S_mo_419894

open MeasureTheory Set Filter OMA.S_mo_419894
open scoped Topology ENNReal

namespace OMA.X_mo_419894

lemma radius_nonneg (z : ℝ × ℝ) : 0 ≤ radius z := Real.sqrt_nonneg _

lemma radius_sq (z : ℝ × ℝ) : radius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  unfold radius
  exact Real.sq_sqrt (by positivity)

lemma fst_le_radius (z : ℝ × ℝ) : |z.1| ≤ radius z := by
  rw [radius, Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]
  linarith [sq_nonneg z.2]

lemma snd_le_radius (z : ℝ × ℝ) : |z.2| ≤ radius z := by
  rw [radius, Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]
  linarith [sq_nonneg z.1]

lemma continuous_radius : Continuous radius := by unfold radius; fun_prop

@[simp] lemma radius_neg (z : ℝ × ℝ) : radius (-z) = radius z := by
  simp [radius]

@[simp] lemma kernel_neg (z : ℝ × ℝ) : kernel (-z) = -kernel z := by
  simp [kernel, neg_div]

lemma annulus_result {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    let A := {z | ε ≤ radius z ∧ radius z ≤ R}
    IntegrableOn kernel A ∧ ∫ z in A, kernel z = 0 := by
  let A := {z | ε ≤ radius z ∧ radius z ≤ R}
  have hAc : IsClosed A := (isClosed_le continuous_const continuous_radius).inter
    (isClosed_le continuous_radius continuous_const)
  have hAk : IsCompact A := by
    apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hAc
    intro z hz
    have hu : radius z ≤ R := hz.2
    exact ⟨abs_le.mp ((fst_le_radius z).trans hu), abs_le.mp ((snd_le_radius z).trans hu)⟩
  have hcont : ContinuousOn kernel A := by
    unfold kernel
    exact continuous_fst.continuousOn.div (continuous_radius.pow 3).continuousOn
      fun z hz => pow_ne_zero _ (hε.trans_le hz.1).ne'
  refine ⟨hcont.integrableOn_compact hAk, ?_⟩
  rw [← integral_indicator hAc.measurableSet]
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.neg _
  have hmp : MeasurePreserving e volume volume := Measure.measurePreserving_neg volume
  have hI := hmp.integral_comp' (A.indicator kernel)
  have hodd (z : ℝ × ℝ) : A.indicator kernel (e z) = -(A.indicator kernel z) := by
    have he : e z = -z := rfl
    rw [he]
    have hm : -z ∈ A ↔ z ∈ A := by change (ε ≤ radius (-z) ∧ radius (-z) ≤ R) ↔ _; simp [A]
    by_cases hz : z ∈ A <;> simp [Set.indicator, hm, hz]
  simp_rw [hodd, integral_neg] at hI
  linarith

def box (t : ℝ) : Set (ℝ × ℝ) := Icc t (2*t) ×ˢ Icc 0 t

lemma box_subset {ε t : ℝ} (ht : ε ≤ t) : box t ⊆ {z | ε ≤ radius z} := by
  intro z hz
  have hz₁ : t ≤ z.1 := hz.1.1
  exact (ht.trans hz₁).trans ((le_abs_self _).trans (fst_le_radius z))

lemma box_kernel_lower {t : ℝ} (ht : 0 < t) (z : ℝ × ℝ) (hz : z ∈ box t) :
    1 / (27 * t^2) ≤ |kernel z| := by
  have hx : t ≤ z.1 := hz.1.1
  have hy : 0 ≤ z.2 := hz.2.1
  have hx' : z.1 ≤ 2 * t := hz.1.2
  have hy' : z.2 ≤ t := hz.2.2
  have hp : 0 < radius z := ht.trans_le (hx.trans ((le_abs_self _).trans (fst_le_radius z)))
  have hr : radius z ≤ 3 * t := by
    have h1 : z.1^2 ≤ (2*t)^2 := pow_le_pow_left₀ (ht.le.trans hx) hx' _
    have h2 : z.2^2 ≤ t^2 := pow_le_pow_left₀ hy hy' _
    by_contra! h
    have h3 : (3*t)^2 < radius z^2 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    nlinarith [radius_sq z, sq_nonneg t]
  unfold kernel
  rw [abs_of_nonneg (div_nonneg (ht.le.trans hx) (pow_nonneg hp.le _))]
  calc
    _ = t / (3 * t)^3 := by field_simp; ring
    _ ≤ z.1 / (3 * t)^3 := div_le_div_of_nonneg_right hx (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (ht.le.trans hx) (pow_pos hp _)
      (pow_le_pow_left₀ hp.le hr _)

lemma box_volume {t : ℝ} (ht : 0 < t) : (volume : Measure (ℝ × ℝ)).real (box t) = t^2 := by
  change ((volume : Measure ℝ).prod volume).real (Icc t (2*t) ×ˢ Icc 0 t) = _
  rw [measureReal_def, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ 2*t-t by linarith), sub_zero, ENNReal.toReal_ofReal ht.le]
  ring

lemma not_integrable_exterior {ε : ℝ} (hε : 0 < ε) :
    ¬ IntegrableOn kernel {z | ε ≤ radius z} := by
  intro h
  let E := {z | ε ≤ radius z}
  have hEm : MeasurableSet E := (isClosed_le continuous_const continuous_radius).measurableSet
  let H : (ℝ × ℝ) → ℝ := E.indicator fun z => |kernel z|
  have hH : Integrable H := by
    apply (integrable_indicator_iff hEm).mpr
    simpa only [IntegrableOn, E, Real.norm_eq_abs] using h.norm
  have hH₀ (z : ℝ × ℝ) : 0 ≤ H z := Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  let t (n : ℕ) : ℝ := ε + n
  let F (n : ℕ) := (box (t n)).indicator H
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have hBox (n : ℕ) : MeasurableSet (box (t n)) := measurableSet_Icc.prod measurableSet_Icc
  have hF (n : ℕ) : AEStronglyMeasurable (F n) := hH.aestronglyMeasurable.indicator (hBox n)
  have hBound (n : ℕ) : ∀ᵐ z ∂volume, ‖F n z‖ ≤ H z := ae_of_all _ fun z => by
    by_cases hz : z ∈ box (t n)
    · simp [F, hz, Real.norm_of_nonneg (hH₀ z)]
    · simpa [F, hz] using hH₀ z
  have hLim : ∀ᵐ z ∂volume, Tendsto (fun n => F n z) atTop (𝓝 (0 : ℝ)) := ae_of_all _ fun z => by
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_gt z.1
    apply eventually_atTop.mpr
    refine ⟨N, fun n hn => ?_⟩
    have hlt : z.1 < t n := by dsimp [t]; linarith [show (N : ℝ) ≤ n by exact_mod_cast hn]
    have hz : z ∉ box (t n) := fun hz => hlt.not_ge hz.1.1
    simp [F, hz]
  have hT := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) H hF hH hBound hLim
  have hLower (n : ℕ) : 1 / 27 ≤ ∫ z, F n z := by
    rw [integral_indicator (hBox n)]
    have hConst : IntegrableOn (fun _ : ℝ × ℝ => 1 / (27 * (t n)^2)) (box (t n)) :=
      continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hle : ∀ z ∈ box (t n), 1 / (27 * (t n)^2) ≤ H z := by
      intro z hz
      have he : z ∈ E := box_subset (show ε ≤ t n from le_add_of_nonneg_right (Nat.cast_nonneg n)) hz
      simpa [H, he] using box_kernel_lower (ht n) z hz
    have hm := setIntegral_mono_on hConst hH.integrableOn (hBox n) hle
    rw [setIntegral_const, box_volume (ht n), smul_eq_mul] at hm
    have he : (t n)^2 * (1 / (27 * (t n)^2)) = 1 / 27 := by field_simp [(ht n).ne']
    rwa [he] at hm
  simp only [integral_zero] at hT
  have hfalse : (1 / 27 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hT (Eventually.of_forall hLower)
  norm_num at hfalse

end OMA.X_mo_419894

open OMA.X_mo_419894

theorem OMA.solution : type_of% @OMA.S_mo_419894.main := by
  intro ε hε
  exact ⟨annulus_result hε, not_integrable_exterior hε⟩
