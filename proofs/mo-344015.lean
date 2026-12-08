import OMAStatements.S_mo_344015
import Mathlib

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace OMA.S_mo_344015

noncomputable def gam (d : ℕ) : Measure (Point d) := Measure.pi fun _ : Fin d => gaussianReal 0 1

noncomputable def nrm {d : ℕ} (z : Point d) : ℝ := Real.sqrt (∑ j, (z j) ^ 2)

noncomputable def phi {d : ℕ} (z : Point d) : Point d := fun i => z i / nrm z

theorem phi_meas (d : ℕ) : Measurable (phi (d := d)) := by
  unfold phi nrm; fun_prop

theorem sphereLaw_eq (d : ℕ) : sphereLaw d = (gam d).map phi := rfl

theorem phi_bound {d : ℕ} (z : Point d) (i : Fin d) : |phi z i| ≤ 1 := by
  unfold phi
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (∑ j, (z j) ^ 2)) with h | h
  · unfold nrm; rw [← h]; simp
  · have h' : 0 < nrm z := h
    rw [abs_div, abs_of_pos h', div_le_one h']
    unfold nrm
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact Finset.single_le_sum (f := fun j => (z j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem phi_sq_sum {d : ℕ} (z : Point d) (hz : z ≠ 0) : ∑ i, (phi z i) ^ 2 = 1 := by
  have hpos : 0 < ∑ j, (z j) ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra h; push Not at h; exact hz (funext h)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => (z j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  unfold phi nrm
  simp_rw [div_pow, Real.sq_sqrt hpos.le]
  rw [← Finset.sum_div, div_self hpos.ne']

theorem gam_zero {d : ℕ} (hd : 0 < d) : gam d {0} = 0 := by
  have : ({0} : Set (Point d)) = Set.univ.pi (fun _ => ({0} : Set ℝ)) := by
    ext z; simp [funext_iff]
  rw [this, gam, Measure.pi_pi]
  apply Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩)
  exact gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)

theorem int_bdd {d : ℕ} (f : Point d → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ z, ‖f z‖ ≤ C) :
    Integrable f (gam d) := by
  unfold gam
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

noncomputable def E2 (d : ℕ) (i j : Fin d) : ℝ := ∫ z, phi z i * phi z j ∂(gam d)

theorem E2_int {d : ℕ} (i j : Fin d) : Integrable (fun z => phi z i * phi z j) (gam d) := by
  apply int_bdd _ (by
    have := phi_meas d
    fun_prop) 1
  intro z
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := phi_bound z i
  have h2 := phi_bound z j
  nlinarith [abs_nonneg (phi z i), abs_nonneg (phi z j)]

noncomputable def refl {d : ℕ} (i : Fin d) (z : Point d) : Point d :=
  fun k => if k = i then -z k else z k

theorem refl_mp {d : ℕ} (i : Fin d) : MeasurePreserving (refl i) (gam d) (gam d) := by
  unfold gam
  have := measurePreserving_pi (fun _ : Fin d => gaussianReal 0 1) (fun _ : Fin d => gaussianReal 0 1)
    (f := fun k => if k = i then (fun x : ℝ => -x) else id) (fun k => by
      by_cases hk : k = i
      · simp only [hk, if_true]
        refine ⟨measurable_neg, ?_⟩
        rw [gaussianReal_map_neg, neg_zero]
      · simp only [hk, if_false]
        exact MeasurePreserving.id _)
  convert this using 1
  funext z k
  unfold refl
  by_cases hk : k = i <;> simp [hk]

theorem nrm_refl {d : ℕ} (i : Fin d) (z : Point d) : nrm (refl i z) = nrm z := by
  unfold nrm refl
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = i <;> simp [hk]

theorem E2_off {d : ℕ} (i j : Fin d) (hij : i ≠ j) : E2 d i j = 0 := by
  have h := refl_mp (d := d) i
  have e1 : E2 d i j = ∫ z, phi (refl i z) i * phi (refl i z) j ∂(gam d) := by
    unfold E2
    rw [← h.map_eq, integral_map h.measurable.aemeasurable]
    · rw [h.map_eq]
    · rw [h.map_eq]; exact (E2_int i j).aestronglyMeasurable
  have e2 : ∀ z, phi (refl i z) i * phi (refl i z) j = -(phi z i * phi z j) := by
    intro z
    unfold phi
    rw [nrm_refl]
    unfold refl
    simp [Ne.symm hij]
    ring
  simp_rw [e2, integral_neg] at e1
  unfold E2 at e1 ⊢
  linarith

theorem E2_diag {d : ℕ} (i k : Fin d) : E2 d i i = E2 d k k := by
  let σ := Equiv.swap i k
  have h := measurePreserving_arrowCongr' (fun _ : Fin d => gaussianReal 0 1)
    (fun _ : Fin d => gaussianReal 0 1) σ (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id _)
  have hS : ∀ z : Point d, (MeasurableEquiv.arrowCongr' σ (MeasurableEquiv.refl ℝ)) z =
      fun a => z (σ.symm a) := by
    intro z; rfl
  have hn : ∀ z : Point d, nrm (fun a => z (σ.symm a)) = nrm z := by
    intro z
    unfold nrm
    congr 1
    exact Equiv.sum_comp σ.symm (fun j => (z j) ^ 2)
  have e1 : E2 d k k = ∫ z, phi ((MeasurableEquiv.arrowCongr' σ (MeasurableEquiv.refl ℝ)) z) k *
      phi ((MeasurableEquiv.arrowCongr' σ (MeasurableEquiv.refl ℝ)) z) k ∂(gam d) := by
    unfold E2 gam
    rw [h.integral_comp' (fun z => phi z k * phi z k)]
  rw [e1]
  unfold E2
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [hS, phi, hn]
  simp [σ, Equiv.swap_apply_right]

theorem E2_sum {d : ℕ} (hd : 0 < d) : ∑ i, E2 d i i = 1 := by
  unfold E2
  rw [← integral_finsetSum _ (fun i _ => E2_int i i)]
  have : ∀ᵐ z ∂(gam d), ∑ i, phi z i * phi z i = 1 := by
    have h0 : ∀ᵐ z ∂(gam d), z ≠ 0 := by
      rw [ae_iff]; simpa using gam_zero hd
    filter_upwards [h0] with z hz
    rw [← phi_sq_sum z hz]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [integral_congr_ae this]
  unfold gam
  simp

theorem partI : ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ), 0 < d →
      (∫ u, quadratic A u ∂(sphereLaw d)) = A.trace / (d : ℝ) := by
  intro d A hd
  rw [sphereLaw_eq, integral_map (phi_meas d).aemeasurable (by unfold quadratic; fun_prop)]
  have hint : ∀ i j, Integrable (fun z => phi z i * A i j * phi z j) (gam d) := by
    intro i j
    have := (E2_int i j).const_mul (A i j)
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only; ring
  unfold quadratic
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)]
  simp_rw [fun i => integral_finsetSum _ (fun j (_ : j ∈ Finset.univ) => hint i j)]
  have e : ∀ i j, ∫ z, phi z i * A i j * phi z j ∂(gam d) = A i j * E2 d i j := by
    intro i j
    unfold E2
    rw [← integral_const_mul]
    congr 1; funext z; ring
  simp_rw [e]
  have hc : ∀ i, E2 d i i = 1 / d := by
    intro i
    have h1 := E2_sum hd
    have h2 : ∑ k : Fin d, E2 d k k = ∑ _k : Fin d, E2 d i i :=
      Finset.sum_congr rfl fun k _ => (E2_diag i k).symm
    rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have : (d : ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  have hrow : ∀ i, ∑ j, A i j * E2 d i j = A i i * (1 / d) := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [hc]
    · intro j _ hji; rw [E2_off i j (Ne.symm hji), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hrow]
  rw [Matrix.trace, ← Finset.sum_mul]
  simp [div_eq_mul_inv]

noncomputable def phiF (t : ℝ) : ℝ := t * Real.log t - t + 1

theorem phiF_bound (s : ℝ) (hs : |s| ≤ 1 / 2) : |phiF (1 + s) - s ^ 2 / 2| ≤ 4 * |s| ^ 3 := by
  have h1 : |(-s)| < 1 := by rw [abs_neg]; linarith
  have hl := Real.abs_log_sub_add_sum_range_le h1 2
  set E := Real.log (1 + s) - s + s ^ 2 / 2 with hE
  have hE1 : |E| ≤ |s| ^ 3 / (1 - |s|) := by
    have e : (∑ i ∈ Finset.range 2, (-s) ^ (i + 1) / ((i : ℝ) + 1) + Real.log (1 - -s)) = E := by
      rw [hE]; simp [Finset.sum_range_succ]; ring_nf
    rw [e, abs_neg] at hl
    exact hl
  have hE' : |E| ≤ 2 * |s| ^ 3 := by
    have h2 : |s| ^ 3 / (1 - |s|) ≤ 2 * |s| ^ 3 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg (abs_nonneg s) 3]
    linarith
  have key : phiF (1 + s) - s ^ 2 / 2 = -s ^ 3 / 2 + (1 + s) * E := by
    unfold phiF; rw [hE]; ring
  have h3 : |1 + s| ≤ 3 / 2 := by
    rw [abs_le]; constructor <;> cases abs_cases s <;> linarith
  rw [key]
  calc |-s ^ 3 / 2 + (1 + s) * E| ≤ |-s ^ 3 / 2| + |(1 + s) * E| := abs_add_le _ _
    _ = |s| ^ 3 / 2 + |1 + s| * |E| := by
        rw [abs_mul, abs_div, abs_neg, abs_pow]; norm_num
    _ ≤ |s| ^ 3 / 2 + (3 / 2) * (2 * |s| ^ 3) := by
        gcongr
    _ ≤ 4 * |s| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg s) 3]

theorem div_eq {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ θ : Point d)
    (hpos : ∀ θ x, 0 < p θ x) (hsum : ∀ θ, ∑ x, p θ x = 1) :
    divergence p θ θ₀ = ∑ x, p θ₀ x * phiF (p θ x / p θ₀ x) := by
  have e : ∀ x, p θ₀ x * phiF (p θ x / p θ₀ x) =
      p θ x * Real.log (p θ x / p θ₀ x) + (p θ₀ x - p θ x) := by
    intro x
    have hq := (hpos θ₀ x).ne'
    unfold phiF
    field_simp
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, hsum, sub_self, add_zero]
  rfl

theorem score_eq {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ : Point d)
    (hpos : ∀ θ x, 0 < p θ x) (x : Fin m) (hD : HasFDerivAt (fun θ => p θ x)
      (fderiv ℝ (fun θ => p θ x) θ₀) θ₀) (i : Fin d) :
    logScore p θ₀ x i = fderiv ℝ (fun θ => p θ x) θ₀ (Pi.single i 1) / p θ₀ x := by
  unfold logScore
  have hline : HasDerivAt (fun t : ℝ => θ₀ + t • (Pi.single i 1 : Point d))
      (Pi.single i 1 : Point d) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : Point d)).const_add θ₀
    simpa using this
  have hD' : HasFDerivAt (fun θ => p θ x) (fderiv ℝ (fun θ => p θ x) θ₀)
      (θ₀ + (0 : ℝ) • (Pi.single i 1 : Point d)) := by simpa using hD
  have hc := hD'.comp_hasDerivAt (0 : ℝ) hline
  have hl := hc.log (by simp only [Function.comp, zero_smul, add_zero]; exact (hpos θ₀ x).ne')
  have := hl.deriv
  simp only [Function.comp, zero_smul, add_zero] at this
  exact this

theorem lin_sum {d : ℕ} (D : Point d →L[ℝ] ℝ) (u : Point d) :
    D u = ∑ i, u i * D (Pi.single i 1) := by
  have := LinearMap.pi_apply_eq_sum_univ D.toLinearMap u
  rw [ContinuousLinearMap.coe_coe] at this
  rw [this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

theorem quad_eq {d m : ℕ} (q : Fin m → ℝ) (s : Fin m → Fin d → ℝ) (u : Point d) :
    ∑ x, q x * (∑ i, u i * s x i) ^ 2 =
      ∑ i, ∑ j, u i * (∑ x, q x * s x i * s x j) * u j := by
  simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem perx (q P Dv Du r η' M : ℝ) (hq : 0 < q) (hr : r ≠ 0) (hDv : Dv = r * Du)
    (hL : |Du / q| ≤ M) (ha : |P - q - Dv| ≤ η' * q * |r|) (hη : 0 ≤ η') (hη1 : η' ≤ 1)
    (hrM : |r| * (M + 1) ≤ 1 / 2) :
    |q * phiF (P / q) / r ^ 2 - q * (Du / q) ^ 2 / 2| ≤
      q * (4 * |r| * (M + 1) ^ 3 + η' * (2 * M + 1)) := by
  set L := Du / q with hLdef
  set Δ := P / q - 1 with hΔ
  have hM : 0 ≤ M := le_trans (abs_nonneg _) hL
  have hr0 : 0 < |r| := abs_pos.2 hr
  have hadef : Δ - r * L = (P - q - Dv) / q := by
    rw [hΔ, hLdef, hDv]; field_simp
  have ha' : |Δ - r * L| ≤ η' * |r| := by
    rw [hadef, abs_div, abs_of_pos hq, div_le_iff₀ hq]; linarith
  have hrL : |r * L| ≤ |r| * M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hL (abs_nonneg _)
  have hΔb : |Δ| ≤ |r| * (M + 1) := by
    have : |Δ| ≤ |Δ - r * L| + |r * L| := by
      calc |Δ| = |(Δ - r * L) + r * L| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    nlinarith
  have hΔh : |Δ| ≤ 1 / 2 := le_trans hΔb hrM
  have hb := phiF_bound Δ hΔh
  have hPq : P / q = 1 + Δ := by rw [hΔ]; ring
  have hsq : |Δ ^ 2 - (r * L) ^ 2| ≤ η' * |r| * (|r| * (2 * M + 1)) := by
    rw [sq_sub_sq, abs_mul]
    have h1 : |Δ + r * L| ≤ |r| * (2 * M + 1) := by
      calc |Δ + r * L| ≤ |Δ| + |r * L| := abs_add_le _ _
        _ ≤ |r| * (M + 1) + |r| * M := add_le_add hΔb hrL
        _ = |r| * (2 * M + 1) := by ring
    calc |Δ + r * L| * |Δ - r * L| ≤ (|r| * (2 * M + 1)) * (η' * |r|) :=
          mul_le_mul h1 ha' (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hcube : |Δ| ^ 3 ≤ (|r| * (M + 1)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hΔb 3
  have hmain : |phiF (1 + Δ) - r ^ 2 * L ^ 2 / 2| ≤
      r ^ 2 * (4 * |r| * (M + 1) ^ 3 + η' * (2 * M + 1)) := by
    have e : phiF (1 + Δ) - r ^ 2 * L ^ 2 / 2 =
        (phiF (1 + Δ) - Δ ^ 2 / 2) + (Δ ^ 2 - (r * L) ^ 2) / 2 := by ring
    rw [e]
    have hr2 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
    calc |(phiF (1 + Δ) - Δ ^ 2 / 2) + (Δ ^ 2 - (r * L) ^ 2) / 2|
        ≤ |phiF (1 + Δ) - Δ ^ 2 / 2| + |(Δ ^ 2 - (r * L) ^ 2) / 2| := abs_add_le _ _
      _ ≤ 4 * |Δ| ^ 3 + η' * |r| * (|r| * (2 * M + 1)) / 2 := by
          rw [abs_div, abs_two]; gcongr
      _ ≤ 4 * (|r| * (M + 1)) ^ 3 + η' * |r| * (|r| * (2 * M + 1)) := by
          have : 0 ≤ η' * |r| * (|r| * (2 * M + 1)) := by positivity
          nlinarith
      _ = r ^ 2 * (4 * |r| * (M + 1) ^ 3 + η' * (2 * M + 1)) := by rw [hr2]; ring
  have hr2pos : 0 < r ^ 2 := by positivity
  have e2 : q * phiF (P / q) / r ^ 2 - q * L ^ 2 / 2 =
      q * ((phiF (1 + Δ) - r ^ 2 * L ^ 2 / 2) / r ^ 2) := by
    rw [hPq]; field_simp
  rw [e2, abs_mul, abs_of_pos hq, abs_div, abs_of_pos hr2pos]
  apply mul_le_mul_of_nonneg_left _ hq.le
  rw [div_le_iff₀ hr2pos]
  linarith

theorem unif {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ : Point d)
    (hpos : ∀ θ x, 0 < p θ x) (hsum : ∀ θ, ∑ x, p θ x = 1) (D : Fin m → (Point d →L[ℝ] ℝ))
    (hD : ∀ x, HasFDerivAt (fun θ => p θ x) (D x) θ₀) :
    ∀ ε > 0, ∃ δ > 0, ∀ r : ℝ, r ≠ 0 → |r| < δ → ∀ u : Point d, ‖u‖ ≤ 1 →
      |divergence p (θ₀ + r • u) θ₀ / r ^ 2 - ∑ x, p θ₀ x * (D x u / p θ₀ x) ^ 2 / 2| ≤ ε := by
  intro ε hε
  set M := ∑ x, ‖D x‖ / p θ₀ x with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun x _ => div_nonneg (norm_nonneg _) (hpos θ₀ x).le
  set C := 4 * (M + 1) ^ 3 + (2 * M + 1) with hC
  have hC0 : 0 < C := by positivity
  set η' := min (ε / (2 * C)) 1 with hη'
  have hη0 : 0 < η' := lt_min (by positivity) one_pos
  have hev : ∀ᶠ v in 𝓝 (0 : Point d), ∀ x,
      ‖p (θ₀ + v) x - p θ₀ x - D x v‖ ≤ (η' * p θ₀ x) * ‖v‖ :=
    Filter.eventually_all.2 fun x =>
      (hasFDerivAt_iff_isLittleO_nhds_zero.1 (hD x)).def (mul_pos hη0 (hpos θ₀ x))
  obtain ⟨δ₁, hδ₁, hδ₁P⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min δ₁ (min (1 / (2 * (M + 1))) (ε / (2 * C))), by positivity, ?_⟩
  intro r hr hrδ u hu
  have hr1 : |r| < δ₁ := lt_of_lt_of_le hrδ (min_le_left _ _)
  have hr2 : |r| < 1 / (2 * (M + 1)) :=
    lt_of_lt_of_le hrδ ((min_le_right _ _).trans (min_le_left _ _))
  have hr3 : |r| < ε / (2 * C) :=
    lt_of_lt_of_le hrδ ((min_le_right _ _).trans (min_le_right _ _))
  have hv : ‖r • u‖ ≤ |r| := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) hu
  have hP := hδ₁P (show dist (r • u) 0 < δ₁ by rw [dist_zero_right]; linarith)
  have hrM : |r| * (M + 1) ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hr2; linarith
  rw [div_eq p θ₀ (θ₀ + r • u) hpos hsum, Finset.sum_div, ← Finset.sum_sub_distrib]
  have hbound : ∀ x, |p θ₀ x * phiF (p (θ₀ + r • u) x / p θ₀ x) / r ^ 2 -
      p θ₀ x * (D x u / p θ₀ x) ^ 2 / 2| ≤ p θ₀ x * (4 * |r| * (M + 1) ^ 3 + η' * (2 * M + 1)) := by
    intro x
    have hq := hpos θ₀ x
    refine perx (p θ₀ x) (p (θ₀ + r • u) x) (D x (r • u)) (D x u) r η' M hq hr
      (by rw [map_smul, smul_eq_mul]) ?_ ?_ hη0.le (min_le_right _ _) hrM
    · rw [abs_div, abs_of_pos hq]
      calc |D x u| / p θ₀ x ≤ ‖D x‖ / p θ₀ x := by
            apply div_le_div_of_nonneg_right _ hq.le
            calc |D x u| = ‖D x u‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖D x‖ * ‖u‖ := (D x).le_opNorm u
              _ ≤ ‖D x‖ := mul_le_of_le_one_right (norm_nonneg _) hu
        _ ≤ M := Finset.single_le_sum (f := fun x => ‖D x‖ / p θ₀ x)
            (fun x _ => div_nonneg (norm_nonneg _) (hpos θ₀ x).le) (Finset.mem_univ x)
    · have h := hP x
      rw [Real.norm_eq_abs] at h
      calc _ ≤ η' * p θ₀ x * ‖r • u‖ := h
        _ ≤ η' * p θ₀ x * |r| := mul_le_mul_of_nonneg_left hv (by positivity)
  calc |∑ x, (p θ₀ x * phiF (p (θ₀ + r • u) x / p θ₀ x) / r ^ 2 -
        p θ₀ x * (D x u / p θ₀ x) ^ 2 / 2)|
      ≤ ∑ x, |p θ₀ x * phiF (p (θ₀ + r • u) x / p θ₀ x) / r ^ 2 -
        p θ₀ x * (D x u / p θ₀ x) ^ 2 / 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, p θ₀ x * (4 * |r| * (M + 1) ^ 3 + η' * (2 * M + 1)) :=
        Finset.sum_le_sum fun x _ => hbound x
    _ = 4 * |r| * (M + 1) ^ 3 + η' * (2 * M + 1) := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ε := by
        have hM1 : 0 ≤ (M + 1) ^ 3 := by positivity
        have h1 : 4 * |r| * (M + 1) ^ 3 + η' * (2 * M + 1) ≤ |r| * C + η' * C := by
          rw [hC]
          have : 0 ≤ |r| * (2 * M + 1) := by positivity
          have : 0 ≤ η' * (4 * (M + 1) ^ 3) := by positivity
          nlinarith
        have h2 : η' * C ≤ ε / 2 := by
          have : η' ≤ ε / (2 * C) := min_le_left _ _
          rw [le_div_iff₀ (by positivity)] at this
          linarith
        have h3 : |r| * C ≤ ε / 2 := by
          rw [lt_div_iff₀ (by positivity)] at hr3
          linarith
        linarith

theorem quad_bound {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u : Point d) (hu : ∀ i, |u i| ≤ 1) :
    |quadratic A u| ≤ ∑ i, ∑ j, |A i j| := by
  unfold quadratic
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul]
  have h1 := hu i
  have h2 := hu j
  have := abs_nonneg (A i j)
  calc |u i| * |A i j| * |u j| ≤ 1 * |A i j| * 1 := by gcongr
    _ = |A i j| := by ring

theorem partII : ∀ (d m : ℕ) (p : Point d → Fin m → ℝ) (θ₀ : Point d),
      0 < d → (∀ θ x, 0 < p θ x) → (∀ θ, ∑ x, p θ x = 1) →
      (∀ x, ContDiff ℝ 2 (fun θ => p θ x)) →
      (fisher p θ₀).trace = ∑ x, p θ₀ x * ∑ i, (logScore p θ₀ x i) ^ 2 ∧
      Tendsto (fun r : ℝ =>
        (∫ u, divergence p (θ₀ + r • u) θ₀ ∂(sphereLaw d)) / r ^ 2)
        (nhdsWithin (0 : ℝ) ({0}ᶜ)) (𝓝 ((fisher p θ₀).trace / (2 * (d : ℝ)))) := by
  intro d m p θ₀ hd hpos hsum hC
  have hD : ∀ x, HasFDerivAt (fun θ => p θ x) (fderiv ℝ (fun θ => p θ x) θ₀) θ₀ := fun x =>
    ((hC x).differentiable (by norm_num)).differentiableAt.hasFDerivAt
  set D := fun x => fderiv ℝ (fun θ => p θ x) θ₀ with hDdef
  have hs : ∀ x i, logScore p θ₀ x i = D x (Pi.single i 1) / p θ₀ x :=
    fun x i => score_eq p θ₀ hpos x (hD x) i
  have hT : ∀ u, ∑ x, p θ₀ x * (D x u / p θ₀ x) ^ 2 / 2 = quadratic (fisher p θ₀) u / 2 := by
    intro u
    rw [← Finset.sum_div]
    congr 1
    have e : ∀ x, D x u / p θ₀ x = ∑ i, u i * logScore p θ₀ x i := by
      intro x
      rw [lin_sum (D x) u, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs]; ring
    simp_rw [e]
    rw [quad_eq (fun x => p θ₀ x) (fun x i => logScore p θ₀ x i) u]
    rfl
  constructor
  · unfold Matrix.trace fisher
    simp only [Matrix.diag]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · have hpc : ∀ x, Continuous (fun θ => p θ x) := fun x => (hC x).continuous
    have hGc : ∀ r : ℝ, Continuous (fun u : Point d => divergence p (θ₀ + r • u) θ₀) := by
      intro r
      unfold divergence
      refine continuous_finsetSum _ fun x _ => ?_
      have h1 : Continuous (fun u : Point d => p (θ₀ + r • u) x) :=
        (hpc x).comp (by fun_prop : Continuous fun u : Point d => θ₀ + r • u)
      exact h1.mul ((h1.div_const _).log fun u => (div_pos (hpos _ x) (hpos θ₀ x)).ne')
    have hqc : Continuous (fun u : Point d => quadratic (fisher p θ₀) u) := by
      unfold quadratic; fun_prop
    have hphi1 : ∀ z : Point d, ‖phi z‖ ≤ 1 := fun z =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
        rw [Real.norm_eq_abs]; exact phi_bound z i
    set B := ∑ i, ∑ j, |fisher p θ₀ i j| with hB
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hU⟩ := unif p θ₀ hpos hsum D hD (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun r hr hrd => ?_⟩
    have hr0 : r ≠ 0 := hr
    rw [Real.dist_eq, sub_zero] at hrd
    have hpt : ∀ z, |divergence p (θ₀ + r • phi z) θ₀ / r ^ 2 -
        quadratic (fisher p θ₀) (phi z) / 2| ≤ ε / 2 := by
      intro z
      rw [← hT]
      exact hU r hr0 hrd (phi z) (hphi1 z)
    have hqb : ∀ z, ‖quadratic (fisher p θ₀) (phi z) / 2‖ ≤ B / 2 := by
      intro z
      rw [Real.norm_eq_abs, abs_div, abs_two]
      exact div_le_div_of_nonneg_right (quad_bound _ _ (phi_bound z)) zero_le_two
    have hInt2 : Integrable (fun z => quadratic (fisher p θ₀) (phi z) / 2) (gam d) :=
      int_bdd _ ((hqc.measurable.comp (phi_meas d)).div_const _) _ hqb
    have hInt1 : Integrable (fun z => divergence p (θ₀ + r • phi z) θ₀ / r ^ 2) (gam d) := by
      refine int_bdd _ (((hGc r).measurable.comp (phi_meas d)).div_const _) (B / 2 + ε / 2) ?_
      intro z
      have h1 := hpt z
      have h2 := hqb z
      rw [Real.norm_eq_abs] at h2 ⊢
      calc |divergence p (θ₀ + r • phi z) θ₀ / r ^ 2|
          = |(divergence p (θ₀ + r • phi z) θ₀ / r ^ 2 - quadratic (fisher p θ₀) (phi z) / 2) +
            quadratic (fisher p θ₀) (phi z) / 2| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ ε / 2 + B / 2 := add_le_add h1 h2
        _ = B / 2 + ε / 2 := by ring
    have hL : (fisher p θ₀).trace / (2 * (d : ℝ)) =
        ∫ z, quadratic (fisher p θ₀) (phi z) / 2 ∂(gam d) := by
      rw [integral_div, ← integral_map (phi_meas d).aemeasurable hqc.aestronglyMeasurable,
        ← sphereLaw_eq, partI d _ hd]
      field_simp
    have hI : (∫ u, divergence p (θ₀ + r • u) θ₀ ∂(sphereLaw d)) / r ^ 2 =
        ∫ z, divergence p (θ₀ + r • phi z) θ₀ / r ^ 2 ∂(gam d) := by
      rw [sphereLaw_eq, integral_map (phi_meas d).aemeasurable (hGc r).aestronglyMeasurable,
        integral_div]
    rw [Real.dist_eq, hI, hL, ← integral_sub hInt1 hInt2]
    haveI : IsProbabilityMeasure (gam d) := by unfold gam; infer_instance
    have hle : ‖∫ z, (divergence p (θ₀ + r • phi z) θ₀ / r ^ 2 -
        quadratic (fisher p θ₀) (phi z) / 2) ∂(gam d)‖ ≤ ε / 2 * (gam d).real Set.univ :=
      norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact hpt z)
    have hprob : (gam d).real Set.univ = 1 := by unfold gam; simp
    rw [hprob, mul_one, Real.norm_eq_abs] at hle
    linarith


end OMA.S_mo_344015

open OMA.S_mo_344015

theorem OMA.solution : type_of% @OMA.S_mo_344015.main := ⟨partI, partII⟩
