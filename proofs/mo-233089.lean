import OMAStatements.S_mo_233089
import Mathlib

namespace OMA.S_mo_233089
open Filter MeasureTheory Submodule
open scoped BigOperators InnerProductSpace ENNReal

noncomputable def vv (n : ℕ) (t : ℕ) : Space n :=
  WithLp.toLp 2 (fun i : Fin (n + 1) => (t : ℝ) ^ (i : ℕ))

lemma vv_ne (n t : ℕ) : vv n t ≠ 0 := by
  intro h
  have := congrArg (fun x : Space n => x 0) h
  simp [vv] at this

lemma card_le (n : ℕ) (u : Space n) (hu : u ≠ 0) (N : ℕ) :
    ((Finset.range N).filter (fun t => ⟪u, vv n t⟫_ℝ = 0)).card ≤ n := by
  classical
  let P : Polynomial ℝ := ∑ i : Fin (n + 1), Polynomial.monomial (i : ℕ) (u i)
  have hev : ∀ t : ℕ, ⟪u, vv n t⟫_ℝ = P.eval (t : ℝ) := by
    intro t
    simp [P, vv, PiLp.inner_apply, Polynomial.eval_finset_sum, mul_comm]
  have hP : P ≠ 0 := by
    intro h0
    apply hu
    ext i
    have := congrArg (fun p : Polynomial ℝ => p.coeff (i : ℕ)) h0
    simp [P, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Fin.val_inj] at this
    simpa using this
  have hdeg : P.natDegree ≤ n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (Polynomial.natDegree_monomial_le _).trans (by have := i.2; omega)
  have hsub : ((Finset.range N).filter (fun t => ⟪u, vv n t⟫_ℝ = 0)).image (fun t : ℕ => (t : ℝ)) ⊆ P.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨t, ⟨_, ht⟩, rfl⟩ := hx
    simp [Polynomial.mem_roots hP, ← hev, ht]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Nat.cast_injective] at h1
  exact h1.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg))

noncomputable def cc (n t : ℕ) : Space n := (‖vv n t‖)⁻¹ • vv n t

lemma cc_norm (n t : ℕ) : ‖cc n t‖ = 1 := by
  have : ‖vv n t‖ ≠ 0 := norm_ne_zero_iff.2 (vv_ne n t)
  simp [cc, norm_smul, this]

lemma cc_inner (n t : ℕ) (u : Space n) : ⟪u, cc n t⟫_ℝ = 0 ↔ ⟪u, vv n t⟫_ℝ = 0 := by
  have : ‖vv n t‖ ≠ 0 := norm_ne_zero_iff.2 (vv_ne n t)
  simp [cc, inner_smul_right, this]

lemma key {n : ℕ} (ν : Measure (Fin (n + 1) → Space n)) [IsProbabilityMeasure ν]
    (hz : ∀ᵐ u ∂ν, u 0 ≠ 0)
    (hinv : ∀ R : Space n ≃ₗᵢ[ℝ] Space n,
      Measure.map (fun u : Fin (n + 1) → Space n => fun i => R (u i)) ν = ν)
    (b0 : Space n) (hb0 : ‖b0‖ = 1) :
    ν {u | ⟪u 0, b0⟫_ℝ = 0} = 0 := by
  have hm : ∀ c : Space n, MeasurableSet {u : Fin (n + 1) → Space n | ⟪u 0, c⟫_ℝ = 0} := by
    intro c
    exact (isClosed_eq ((continuous_apply 0).inner continuous_const) continuous_const).measurableSet
  have heq : ∀ c : Space n, ‖c‖ = 1 →
      ν {u | ⟪u 0, c⟫_ℝ = 0} = ν {u | ⟪u 0, b0⟫_ℝ = 0} := by
    intro c hc
    obtain ⟨R, hR⟩ : ∃ R : Space n ≃ₗᵢ[ℝ] Space n, R b0 = c :=
      ⟨reflection (ℝ ∙ (b0 - c))ᗮ, reflection_sub (by rw [hb0, hc])⟩
    subst hR
    have hmeas : Measurable (fun u : Fin (n + 1) → Space n => fun i => R (u i)) :=
      measurable_pi_lambda _ (fun i => R.continuous.measurable.comp (measurable_pi_apply i))
    calc ν {u | ⟪u 0, R b0⟫_ℝ = 0}
        = (Measure.map (fun u : Fin (n + 1) → Space n => fun i => R (u i)) ν)
            {u | ⟪u 0, R b0⟫_ℝ = 0} := by rw [hinv R]
      _ = ν ((fun u : Fin (n + 1) → Space n => fun i => R (u i)) ⁻¹' {u | ⟪u 0, R b0⟫_ℝ = 0}) :=
          Measure.map_apply hmeas (hm _)
      _ = ν {u | ⟪u 0, b0⟫_ℝ = 0} := by
          congr 1
          ext u
          simp only [Set.mem_preimage, Set.mem_setOf_eq]
          rw [LinearIsometryEquiv.inner_map_map]
  have hsum : ∀ N : ℕ, (N : ℝ≥0∞) * ν {u | ⟪u 0, b0⟫_ℝ = 0} ≤ n := by
    intro N
    calc (N : ℝ≥0∞) * ν {u | ⟪u 0, b0⟫_ℝ = 0}
        = ∑ t ∈ Finset.range N, ν {u | ⟪u 0, cc n t⟫_ℝ = 0} := by
          simp [heq _ (cc_norm n _)]
      _ = ∑ t ∈ Finset.range N, ∫⁻ u, ({u : Fin (n + 1) → Space n | ⟪u 0, cc n t⟫_ℝ = 0}).indicator 1 u ∂ν := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [lintegral_indicator_one (hm _)]
      _ = ∫⁻ u, ∑ t ∈ Finset.range N, ({u : Fin (n + 1) → Space n | ⟪u 0, cc n t⟫_ℝ = 0}).indicator 1 u ∂ν :=
          (lintegral_finset_sum _ (fun t _ => measurable_one.indicator (hm _))).symm
      _ ≤ ∫⁻ _u, (n : ℝ≥0∞) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hz] with u hu
          classical
          simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
          rw [Finset.sum_boole]
          have := card_le n (u 0) hu N
          have h2 : (Finset.range N).filter (fun t => ⟪u 0, cc n t⟫_ℝ = 0)
              = (Finset.range N).filter (fun t => ⟪u 0, vv n t⟫_ℝ = 0) :=
            Finset.filter_congr (fun t _ => cc_inner n t _)
          rw [h2]
          exact_mod_cast this
      _ = n := by simp
  by_contra h
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt h (b := (n : ℝ≥0∞)) (ENNReal.natCast_ne_top n)
  exact absurd (hsum N) (not_le.2 hN)

lemma analysis {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ (Space n)) (d : Fin (n + 1) → ℝ)
    (hd : StrictMono d) (u : Fin (n + 1) → Space n) (r : ℕ) (hr : 0 < r)
    (hu : ⟪u 0, b 0⟫_ℝ ≠ 0) :
    sInf (energy b d u r '' {x | ‖x‖ = 1}) - d 0 ≠ 0 := by
  classical
  intro h0
  have hcont : Continuous (energy b d u r) := by
    unfold energy
    fun_prop
  have hcomp : IsCompact (energy b d u r '' {x : Space n | ‖x‖ = 1}) := by
    have h := (isCompact_sphere (0 : Space n) 1).image_of_continuousOn hcont.continuousOn
    simpa [Metric.sphere, dist_zero_right] using h
  have hne : (energy b d u r '' {x : Space n | ‖x‖ = 1}).Nonempty := by
    refine ⟨_, b 0, ?_, rfl⟩
    simp
  obtain ⟨x, hx, hxe⟩ := hcomp.sInf_mem hne
  have hx1 : ‖x‖ = 1 := hx
  have hE : energy b d u r x = d 0 := by linarith
  set a : Fin (n + 1) → ℝ := fun i => ⟪b i, x⟫_ℝ with ha
  have hs : ∑ i, a i ^ 2 = 1 := by
    have := b.sum_sq_norm_inner_right x
    simpa [ha, hx1] using this
  have h1 : ∑ i, (d i - d 0) * a i ^ 2 +
      ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => i.val < r), ⟪u j, x⟫_ℝ ^ 2 = 0 := by
    have e1 : ∑ i, (d i - d 0) * a i ^ 2 = ∑ i, d i * a i ^ 2 - d 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, mul_one]
    unfold energy at hE
    rw [e1]
    simp only [ha] at hs ⊢
    linarith
  have hn1 : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ (d i - d 0) * a i ^ 2 := by
    intro i _
    have : d 0 ≤ d i := hd.monotone (Fin.zero_le i)
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hn2 : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => i.val < r), 0 ≤ ⟪u j, x⟫_ℝ ^ 2 :=
    fun j _ => sq_nonneg _
  have hz := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg hn1) (Finset.sum_nonneg hn2)).1 h1
  have hz1 := (Finset.sum_eq_zero_iff_of_nonneg hn1).1 hz.1
  have hz2 := (Finset.sum_eq_zero_iff_of_nonneg hn2).1 hz.2
  have hu0 : ⟪u 0, x⟫_ℝ = 0 := by
    have := hz2 0 (by simp [hr])
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have hai : ∀ i, i ≠ 0 → a i = 0 := by
    intro i hi
    have := hz1 i (Finset.mem_univ _)
    have hpos : 0 < d i - d 0 := by
      have : d 0 < d i := hd (Fin.pos_iff_ne_zero.2 hi)
      linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
  have hrep : x = ∑ i, a i • b i := (b.sum_repr' x).symm
  have hu1 : ⟪u 0, x⟫_ℝ = a 0 * ⟪u 0, b 0⟫_ℝ := by
    conv_lhs => rw [hrep]
    rw [inner_sum]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · rw [inner_smul_right]
    · intro i _ hi
      rw [inner_smul_right, hai i hi, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have ha0 : a 0 = 0 := by
    rw [hu1] at hu0
    rcases mul_eq_zero.1 hu0 with h | h
    · exact h
    · exact absurd h hu
  have : ∑ i, a i ^ 2 = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases hi : i = 0
    · subst hi; rw [ha0]; norm_num
    · rw [hai i hi]; norm_num
  linarith

end OMA.S_mo_233089

theorem OMA.solution : type_of% @OMA.S_mo_233089.main := by
  intro m hm hc
  obtain ⟨c, hc0, hev⟩ := hc
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  intro b d hd ν hp hon hinv
  have hr : 0 < m (n + 1) := by
    have h1 := hN (n + 1) (by omega)
    have h2 : (0:ℝ) < c * ((n + 1 : ℕ) : ℝ) := by positivity
    have : (0:ℝ) < (m (n + 1) : ℝ) := lt_of_lt_of_le h2 h1
    exact_mod_cast this
  have hz : ∀ᵐ u ∂ν, u 0 ≠ 0 := by
    filter_upwards [hon] with u hu
    exact hu.ne_zero 0
  have hk := OMA.S_mo_233089.key ν hz hinv (b 0) (b.orthonormal.1 0)
  refine MeasureTheory.measure_mono_null (t := {u | inner ℝ (u 0) (b 0) = 0} ∪ {u | ¬ Orthonormal ℝ u}) ?_ ?_
  · intro u hu
    by_contra hcon
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hcon
    exact OMA.S_mo_233089.analysis b d hd u _ hr hcon.1 hu
  · exact MeasureTheory.measure_union_null hk hon
