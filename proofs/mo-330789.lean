import OMAStatements.S_mo_330789

/-!
# Best responses and Nash equilibria in probability densities

Proof of OMA.S_mo_330789.

Part 1 characterizes best responses in probability densities on (0, 1): a density f
maximizes the expected payoff against a bounded measurable payoff function u if and only
if u(x) ≤ value u f almost everywhere with respect to μ = volume.restrict (Ioo 0 1).
The reverse direction integrates the pointwise inequality against any density g.
The forward direction constructs a uniform density on the positive-measure set where
a measurable modification u' of u strictly exceeds value u f.

Part 2 shows that no pair of probability densities is a Nash equilibrium for the game
with payoffs F₁(x, y) = x and F₂(x, y) = 0. By Part 1, a best response f satisfies
x ≤ c := value id f a.e., which forces 1 ≤ c since (max 0 c, 1) has positive measure.
On the other hand, integrating (1 - x) * f x ≥ 0 gives 1 - c ≥ 0, and equality forces
f = 0 a.e., contradicting ∫ f = 1.
-/

namespace OMA.P_mo_330789

open MeasureTheory Set OMA.S_mo_330789

private lemma isFiniteMeasure_μ : IsFiniteMeasure μ := by
  refine ⟨?_⟩
  rw [μ, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

private lemma integrable_mul_of_density {u g : ℝ → ℝ}
    (hu : AEStronglyMeasurable u μ) (hbdd : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1) (hg : Density g) :
    Integrable (fun x => u x * g x) μ :=
  hg.1.bdd_mul hu (by filter_upwards [hbdd] with x hx; exact hx)

private lemma best_of_ae_le {u f : ℝ → ℝ}
    (hu : AEStronglyMeasurable u μ) (hbdd : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1)
    (hle : ∀ᵐ x ∂μ, u x ≤ value u f) : Best u f := by
  intro g hg
  have h1 : Integrable (fun x => u x * g x) μ := integrable_mul_of_density hu hbdd hg
  have h2 : Integrable (fun x => value u f * g x) μ := hg.1.const_mul (value u f)
  have hmono : ∀ᵐ x ∂μ, u x * g x ≤ value u f * g x := by
    filter_upwards [hle, hg.2.1] with x hux hgx
    exact mul_le_mul_of_nonneg_right hux hgx
  calc value u g = ∫ x, u x * g x ∂μ := rfl
    _ ≤ ∫ x, value u f * g x ∂μ := integral_mono_ae h1 h2 hmono
    _ = value u f * ∫ x, g x ∂μ := integral_const_mul (value u f) g
    _ = value u f := by rw [hg.2.2, mul_one]

private lemma ae_le_of_best {u f : ℝ → ℝ}
    (hu : AEStronglyMeasurable u μ) (hbdd : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1)
    (hbest : Best u f) : ∀ᵐ x ∂μ, u x ≤ value u f := by
  have : IsFiniteMeasure μ := isFiniteMeasure_μ
  by_contra hnot
  set c := value u f
  set u' := hu.mk u
  have hu'_meas : StronglyMeasurable u' := hu.stronglyMeasurable_mk
  have hu'_eq : u =ᵐ[μ] u' := hu.ae_eq_mk
  set S : Set ℝ := {x | c < u' x}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hu'_meas.measurable
  have hS_pos : 0 < μ S := by
    by_contra h0
    have hμ0 : μ S = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hle' : ∀ᵐ x ∂μ, u' x ≤ c := by
      rw [ae_iff]
      simpa [S, not_le] using hμ0
    apply hnot
    filter_upwards [hu'_eq, hle'] with x hx hle_x
    rwa [hx]
  have hS_ne_top : μ S ≠ ⊤ := measure_ne_top μ S
  have hS_real_pos : 0 < μ.real S := ENNReal.toReal_pos hS_pos.ne' hS_ne_top
  set g : ℝ → ℝ := S.indicator (fun _ => (μ.real S)⁻¹)
  have hg_int : Integrable g μ :=
    (integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_ne_top)
  have hg_nonneg : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall fun x =>
    Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr hS_real_pos.le) x
  have hg_one : ∫ x, g x ∂μ = 1 := by
    rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul,
      mul_inv_cancel₀ hS_real_pos.ne']
  have hg : Density g := ⟨hg_int, hg_nonneg, hg_one⟩
  have h_ug_int : Integrable (fun x => u' x * g x) μ := by
    refine (integrable_mul_of_density hu hbdd hg).congr ?_
    filter_upwards [hu'_eq] with x hx
    rw [hx]
  have h_diff_eq : (fun x => (u' x - c) * g x) = (fun x => u' x * g x) - (fun x => c * g x) := by
    ext x
    simp [sub_mul]
  have h_diff_int : Integrable (fun x => (u' x - c) * g x) μ := by
    rw [h_diff_eq]
    exact h_ug_int.sub (hg_int.const_mul c)
  have h_diff_nonneg : 0 ≤ᵐ[μ] fun x => (u' x - c) * g x := by
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ S
    · have h1 : 0 < u' x - c := sub_pos.mpr hx
      have h2 : 0 ≤ g x := by
        simp only [g, Set.indicator_of_mem hx]
        exact inv_nonneg.mpr hS_real_pos.le
      exact mul_nonneg h1.le h2
    · simp [g, hx]
  have h_supp : Function.support (fun x => (u' x - c) * g x) = S := by
    ext x
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or]
    by_cases hx : x ∈ S
    · have h1 : u' x - c ≠ 0 := (sub_pos.mpr hx).ne'
      have h2 : g x ≠ 0 := by
        simp only [g, Set.indicator_of_mem hx, ne_eq, inv_eq_zero]
        exact hS_real_pos.ne'
      exact ⟨fun _ => hx, fun _ => ⟨h1, h2⟩⟩
    · simp [g, hx]
  have h_pos : 0 < ∫ x, (u' x - c) * g x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae h_diff_nonneg h_diff_int, h_supp]
    exact hS_pos
  have h_eq : ∫ x, (u' x - c) * g x ∂μ = value u g - c := by
    have hsub : ∫ x, (u' x - c) * g x ∂μ =
        (∫ x, u' x * g x ∂μ) - (∫ x, c * g x ∂μ) := by
      simpa [sub_mul] using integral_sub h_ug_int (hg_int.const_mul c)
    rw [hsub, integral_const_mul, hg_one, mul_one]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hu'_eq] with x hx
    rw [hx]
  have hgt : c < value u g := sub_pos.mp (h_eq ▸ h_pos)
  exact not_lt_of_ge (hbest g hg) hgt

private lemma best_iff_ae_le {u f : ℝ → ℝ}
    (hu : AEStronglyMeasurable u μ) (hbdd : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1) :
    Best u f ↔ ∀ᵐ x ∂μ, u x ≤ value u f :=
  ⟨ae_le_of_best hu hbdd, best_of_ae_le hu hbdd⟩

private lemma no_equilibrium :
    ¬ ∃ f g : ℝ → ℝ, Density f ∧ Density g ∧
      Best (fun x => ∫ y, x * g y ∂μ) f ∧ Best (fun _ => ∫ x, 0 * f x ∂μ) g := by
  rintro ⟨f, g, hf, hg, hbest_f, _⟩
  have hpayoff : (fun x => ∫ y, x * g y ∂μ) = (id : ℝ → ℝ) := by
    ext x
    rw [integral_const_mul, hg.2.2, mul_one, id_eq]
  rw [hpayoff] at hbest_f
  have hid_meas : AEStronglyMeasurable (id : ℝ → ℝ) μ := measurable_id.aestronglyMeasurable
  have hmem : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hid_bdd : ∀ᵐ x ∂μ, ‖(id : ℝ → ℝ) x‖ ≤ 1 := by
    filter_upwards [hmem] with x hx
    rw [id_eq, Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2.le
  have hle : ∀ᵐ x ∂μ, x ≤ value id f :=
    (best_iff_ae_le hid_meas hid_bdd).mp hbest_f
  set c := value id f
  have h1_le_c : 1 ≤ c := by
    by_contra hlt
    have hlt' : c < 1 := lt_of_not_ge hlt
    set T : Set ℝ := Ioo (max 0 c) 1
    have hT_sub : T ⊆ Ioo 0 1 := fun x hx => ⟨lt_of_le_of_lt (le_max_left 0 c) hx.1, hx.2⟩
    have hT_zero : μ T = 0 := by
      have hsub : T ⊆ {x | ¬ x ≤ c} := fun x hx =>
        not_le.mpr (lt_of_le_of_lt (le_max_right 0 c) hx.1)
      have hzero : μ {x | ¬ x ≤ c} = 0 := ae_iff.mp hle
      exact measure_mono_null hsub hzero
    have hT_pos : 0 < μ T := by
      rw [μ, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hT_sub,
        Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt zero_lt_one hlt'))
    exact hT_pos.ne' hT_zero
  have h_xf_int : Integrable (fun x => x * f x) μ :=
    integrable_mul_of_density hid_meas hid_bdd hf
  have h_sub_eq : (fun x => (1 - x) * f x) = f - (fun x => x * f x) := by
    ext x
    simp [sub_mul]
  have h_sub_int : Integrable (fun x => (1 - x) * f x) μ := by
    rw [h_sub_eq]
    exact hf.1.sub h_xf_int
  have h_sub_nonneg : 0 ≤ᵐ[μ] fun x => (1 - x) * f x := by
    filter_upwards [hmem, hf.2.1] with x hx hfx
    exact mul_nonneg (sub_nonneg.mpr hx.2.le) hfx
  have h_int_eq : ∫ x, (1 - x) * f x ∂μ = 1 - c := by
    have h := integral_sub hf.1 h_xf_int
    simpa [sub_mul, one_mul, hf.2.2, c, value] using h
  have h_int_zero : ∫ x, (1 - x) * f x ∂μ = 0 := by
    have hge : 0 ≤ ∫ x, (1 - x) * f x ∂μ := integral_nonneg_of_ae h_sub_nonneg
    have hle0 : ∫ x, (1 - x) * f x ∂μ ≤ 0 := by linarith
    exact le_antisymm hle0 hge
  have h_ae_zero : (fun x => (1 - x) * f x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae h_sub_nonneg h_sub_int).mp h_int_zero
  have hf_zero : f =ᵐ[μ] 0 := by
    filter_upwards [h_ae_zero, hmem] with x hx hmx
    have h1x : 1 - x ≠ 0 := (sub_pos.mpr hmx.2).ne'
    exact (mul_eq_zero.mp hx).resolve_left h1x
  have h_one_eq_zero : (1 : ℝ) = 0 := by
    calc (1 : ℝ) = ∫ x, f x ∂μ := hf.2.2.symm
      _ = ∫ x, (0 : ℝ) ∂μ := integral_congr_ae hf_zero
      _ = 0 := integral_zero _ _
  exact one_ne_zero h_one_eq_zero

end OMA.P_mo_330789

theorem OMA.solution : type_of% @OMA.S_mo_330789.main :=
  ⟨fun _ _ hu hbdd _ => OMA.P_mo_330789.best_iff_ae_le hu hbdd, OMA.P_mo_330789.no_equilibrium⟩
