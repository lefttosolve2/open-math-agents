import OMAStatements.S_mo_32961

open OMA.S_mo_32961 Polynomial Set

private theorem exterior_preconnected : IsPreconnected {z : ℂ | 1 < ‖z‖} := by
  let f : ℝ × ℂ → ℂ := fun p => p.1 • p.2
  have hs : IsPreconnected (Metric.sphere (0 : ℂ) 1) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _
  have hi := (isPreconnected_Ioi (a := (1 : ℝ))).prod hs
  have hc : Continuous f := continuous_fst.smul continuous_snd
  have he : f '' (Ioi (1 : ℝ) ×ˢ Metric.sphere (0 : ℂ) 1) = {z : ℂ | 1 < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
      have hr' : 1 < r := hr
      have hu' : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
      simpa [f, norm_smul, abs_of_pos (zero_lt_one.trans hr'), hu'] using hr'
    · intro hz
      change 1 < ‖z‖ at hz
      have hz' := zero_lt_one.trans hz
      refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨hz, ?_⟩, ?_⟩
      · simp [inv_mul_cancel₀ hz'.ne']
      · simp only [f, smul_smul, mul_inv_cancel₀ hz'.ne', one_smul]
  exact he ▸ hi.image f hc.continuousOn

private theorem prod_norm_lt_one (s : Multiset ℂ) (hs : s ≠ 0)
    (h : ∀ z ∈ s, ‖z‖ < 1) : ‖s.prod‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons z s ih =>
    have hle : ‖s.prod‖ ≤ 1 := by
      by_cases he : s = 0
      · simp [he]
      · exact (ih he (fun u hu => h u (Multiset.mem_cons_of_mem hu))).le
    rw [Multiset.prod_cons, norm_mul]
    exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_lt
      (by simpa using h z (Multiset.mem_cons_self z s))

private theorem monomial_of_roots_in_open_disk (p : ℤ[X]) (hp : p.Monic)
    (h : ∀ z, (overComplex p).eval z = 0 → ‖z‖ < 1) :
    p = X ^ p.natTrailingDegree := by
  obtain ⟨r, hr⟩ := X_pow_dvd_iff.mpr
    (fun _ hk => coeff_eq_zero_of_lt_natTrailingDegree (p := p) hk)
  have hr' : p = X ^ p.natTrailingDegree * r := hr
  have hrm : r.Monic := (monic_X_pow _).of_mul_monic_left (by rwa [← hr'])
  have hr0 : r.coeff 0 ≠ 0 := by
    have ht := (trailingCoeff_nonzero_iff_nonzero.mpr hp.ne_zero)
    change p.coeff p.natTrailingDegree ≠ 0 at ht
    have he := congrArg (fun t : ℤ[X] => t.coeff p.natTrailingDegree) hr'
    have hcoef : (X ^ p.natTrailingDegree * r).coeff p.natTrailingDegree = r.coeff 0 := by
      simpa only [zero_add] using coeff_X_pow_mul r p.natTrailingDegree 0
    exact (he.trans hcoef) ▸ ht
  let R := overComplex r
  have hRm : R.Monic := hrm.map _
  have hsplit : R.Splits := IsAlgClosed.splits _
  have hroots : R.roots = 0 := by
    by_contra hne
    have hlt : ‖R.coeff 0‖ < 1 := by
      rw [hsplit.coeff_zero_eq_prod_roots_of_monic hRm, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul]
      apply prod_norm_lt_one _ hne
      intro z hz
      apply h
      have hz' : (r.map (Int.castRingHom ℂ)).eval z = 0 := isRoot_of_mem_roots hz
      rw [hr']
      change ((X ^ p.natTrailingDegree * r).map (Int.castRingHom ℂ)).eval z = 0
      rw [Polynomial.map_mul, eval_mul, hz', mul_zero]
    change ‖((r.map (Int.castRingHom ℂ)).coeff 0)‖ < 1 at hlt
    rw [coeff_map] at hlt
    change ‖(r.coeff 0 : ℂ)‖ < 1 at hlt
    rw [Complex.norm_intCast, ← Int.cast_abs] at hlt
    have hlt' : |r.coeff 0| < 1 := by exact_mod_cast hlt
    have habs : 0 ≤ |r.coeff 0| := abs_nonneg _
    have he : |r.coeff 0| = 0 := by omega
    exact hr0 (abs_eq_zero.mp he)
  have hd : R.natDegree = 0 := by rw [hsplit.natDegree_eq_card_roots, hroots]; rfl
  have hdr : r.natDegree = 0 := by
    rwa [show R.natDegree = r.natDegree from hrm.natDegree_map _] at hd
  have h1 := hrm.natDegree_eq_zero.mp hdr
  simpa [h1] using hr'

private theorem monomial_of_unit_circle_bound (q : ℂ[X]) (hq : q.Monic)
    (h : ∀ z, ‖z‖ = 1 → ‖q.eval z‖ ≤ 1) : q = X ^ q.natDegree := by
  classical
  have hsum : (∑ i ∈ q.support, ‖q.coeff i‖ ^ 2) ≤ 1 := by
    rw [q.sum_sq_norm_coeff_eq_circleAverage]
    apply Real.circleAverage_mono_on_of_le_circle
    · exact (show Continuous (fun z => ‖q.eval z‖ ^ 2) by fun_prop).continuousOn.circleIntegrable'
    · intro z hz
      have hz' : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      nlinarith [h z hz', norm_nonneg (q.eval z)]
  have hlead : q.coeff q.natDegree = 1 := hq.coeff_natDegree
  have hmem : q.natDegree ∈ q.support := mem_support_iff.mpr (by simp [hlead])
  apply Polynomial.ext
  intro k
  rw [coeff_X_pow]
  by_cases hk : k = q.natDegree
  · simpa [hk] using hlead
  · rw [if_neg hk]
    by_contra hne
    have hsubset : insert k {q.natDegree} ⊆ q.support := by
      exact Finset.insert_subset_iff.mpr
        ⟨mem_support_iff.mpr hne, Finset.singleton_subset_iff.mpr hmem⟩
    have hh := (Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun i _ _ => sq_nonneg ‖q.coeff i‖)).trans hsum
    simp [hk, hlead] at hh
    exact hne hh

private theorem dominant_is_power (p q : ℤ[X]) (hp : p.Monic) (hq : q.Monic)
    (hcop : ∀ z : ℂ, (overComplex p).eval z = 0 → (overComplex q).eval z ≠ 0)
    (hdom : ∀ z : ℂ, 1 < ‖z‖ → ‖(overComplex q).eval z‖ < ‖(overComplex p).eval z‖) :
    ∃ n : ℕ, 0 < n ∧ p = X ^ n ∧ q = 1 := by
  have hweak (z : ℂ) (hz : 1 ≤ ‖z‖) :
      ‖(overComplex q).eval z‖ ≤ ‖(overComplex p).eval z‖ := by
    have hc : IsClosed {w : ℂ | ‖(overComplex q).eval w‖ ≤ ‖(overComplex p).eval w‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hsub : (Metric.closedBall (0 : ℂ) 1)ᶜ ⊆
        {w | ‖(overComplex q).eval w‖ ≤ ‖(overComplex p).eval w‖} := by
      intro w hw
      exact (hdom w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)).le
    have hz' : z ∈ closure (Metric.closedBall (0 : ℂ) 1)ᶜ := by
      rw [closure_compl, interior_closedBall _ one_ne_zero]
      simpa [Metric.mem_ball, dist_zero_right] using hz
    exact closure_minimal hsub hc hz'
  let n := p.natTrailingDegree
  let m := (overComplex q).natDegree
  have hpX : p = X ^ n := monomial_of_roots_in_open_disk p hp (by
    intro z hroot
    by_contra! hz
    have hzero : (overComplex q).eval z = 0 := by
      apply norm_eq_zero.mp
      simpa [hroot] using hweak z hz
    exact hcop z hroot hzero)
  have hqBound (z : ℂ) (hz : ‖z‖ = 1) : ‖(overComplex q).eval z‖ ≤ 1 := by
    simpa [hpX, norm_pow, hz] using hweak z hz.ge
  have hqX : overComplex q = X ^ m :=
    monomial_of_unit_circle_bound (overComplex q) (hq.map _) hqBound
  have hn : 0 < n := by
    by_contra! hn
    have hn' : n = 0 := by omega
    have hp1 : p = 1 := by simpa [hn'] using hpX
    have ht := hdom (2 : ℂ) (by norm_num)
    have ht' : (2 : ℝ) ^ m < 1 := by simpa [hqX, hp1, norm_pow] using ht
    exact (not_lt_of_ge (one_le_pow₀ (by norm_num))) ht'
  have hm : m = 0 := by
    by_contra hm
    apply hcop 0
    · simp [hpX, zero_pow hn.ne']
    · simp [hqX, zero_pow hm]
  have hq1 : q = 1 := by
    apply map_injective (f := Int.castRingHom ℂ) Int.cast_injective
    simpa [hm] using hqX
  exact ⟨n, hn, hpX, hq1⟩

theorem OMA.solution : type_of% @OMA.S_mo_32961.main := by
  intro p q hp hq hcop
  constructor
  · intro h
    let f : ℂ → ℝ := fun z => ‖(overComplex p).eval z‖ - ‖(overComplex q).eval z‖
    have hf : Continuous f := by dsimp [f]; fun_prop
    have hne (z : ℂ) (hz : z ∈ {z : ℂ | 1 < ‖z‖}) : f z ≠ 0 :=
      fun he => (not_le_of_gt hz) (h z (sub_eq_zero.mp he))
    rcases exterior_preconnected.mapsTo_Ioi_or_Iio hf.continuousOn hne with hd | hd
    · obtain ⟨n, hn, hp', hq'⟩ := dominant_is_power p q hp hq hcop
        (fun z hz => sub_pos.mp (hd hz))
      exact ⟨n, hn, Or.inl ⟨hp', hq'⟩⟩
    · obtain ⟨n, hn, hq', hp'⟩ := dominant_is_power q p hq hp
        (fun z hqz hpz => hcop z hpz hqz) (fun z hz => sub_neg.mp (hd hz))
      exact ⟨n, hn, Or.inr ⟨hq', hp'⟩⟩
  · rintro ⟨n, hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ z he
    · have he' : ‖z‖ ^ n = 1 := by simpa [norm_pow] using he
      by_contra! hz
      exact (ne_of_gt (one_lt_pow₀ hz hn.ne')) he'
    · have he' : ‖z‖ ^ n = 1 := by simpa [norm_pow] using he.symm
      by_contra! hz
      exact (ne_of_gt (one_lt_pow₀ hz hn.ne')) he'
