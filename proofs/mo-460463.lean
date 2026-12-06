import OMAStatements.S_mo_460463

-- Problem: In the limit, do the intersection points of a string figure define a probability measure on the unit disk?
-- Upstream: formal-conjectures statements/mo-460463.lean:0 (declaration OMA.S_mo_460463.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter MeasureTheory Set
open scoped ENNReal

namespace OMA_mo_460463_Proof

private lemma norm_eq_one_of_pow_eq_one {n : ℕ} (hn : n ≠ 0) {a : ℂ} (ha : a ^ n = 1) :
    ‖a‖ = 1 := by
  have hpow : ‖a‖ ^ n = 1 := by
    rw [← norm_pow, ha, norm_one]
  rcases lt_trichotomy ‖a‖ 1 with hlt | heq | hgt
  · exfalso
    exact ne_of_lt (pow_lt_one₀ (norm_nonneg a) hlt hn) hpow
  · exact heq
  · exfalso
    exact ne_of_gt (one_lt_pow₀ hgt hn) hpow

private lemma roots_finite {n : ℕ} (hn : n ≠ 0) : {a : ℂ | a ^ n = 1}.Finite := by
  let p : Polynomial ℂ := Polynomial.X ^ n - 1
  have hp : p ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff n) h0
    simp [p, Polynomial.coeff_one, hn] at hcoeff
  refine (p.roots.toFinset.finite_toSet).subset ?_
  intro a ha
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp,
    Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, p]
  exact sub_eq_zero.mpr ha

private lemma chords_finite {n : ℕ} (hn : n ≠ 0) :
    {s : Set ℂ | OMA.S_mo_460463.IsChord n s}.Finite := by
  have hprod : ({a : ℂ | a ^ n = 1} ×ˢ {a : ℂ | a ^ n = 1}).Finite :=
    (roots_finite hn).prod (roots_finite hn)
  refine (hprod.image (fun p : ℂ × ℂ => segment ℝ p.1 p.2)).subset ?_
  rintro s ⟨a, b, ha, hb, rfl⟩
  exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩

private lemma quadratic_at_most_two {A B C t₁ t₂ t₃ : ℝ} (hA : A ≠ 0) (hne : t₁ ≠ t₂)
    (h1 : A * t₁ ^ 2 + B * t₁ + C = 0)
    (h2 : A * t₂ ^ 2 + B * t₂ + C = 0)
    (h3 : A * t₃ ^ 2 + B * t₃ + C = 0) :
    t₃ = t₁ ∨ t₃ = t₂ := by
  have h12 : (t₂ - t₁) * (A * (t₁ + t₂) + B) = 0 := by linarith
  have hB : B = -A * (t₁ + t₂) := by
    rcases mul_eq_zero.mp h12 with h | h
    · exact absurd (sub_eq_zero.mp h).symm hne
    · linarith
  have h13 : A * (t₃ - t₁) * (t₃ - t₂) = 0 := by
    have hsub : (A * t₃ ^ 2 + B * t₃ + C) - (A * t₁ ^ 2 + B * t₁ + C) = 0 := by linarith
    rw [hB] at hsub
    linarith
  rcases mul_eq_zero.mp h13 with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hA
    · left; linarith
  · right; linarith

private lemma endpoints_on_line {a b z₁ z₂ : ℂ} (hne : z₁ ≠ z₂)
    (hz₁ : z₁ ∈ segment ℝ a b) (hz₂ : z₂ ∈ segment ℝ a b) :
    ∃ s₁ s₂ : ℝ, s₁ ≠ s₂ ∧
      a = z₁ + (s₁ : ℂ) * (z₂ - z₁) ∧
      b = z₁ + (s₂ : ℂ) * (z₂ - z₁) := by
  rcases hz₁ with ⟨u₁, v₁, _, _, huv₁, h1⟩
  rcases hz₂ with ⟨u₂, v₂, _, _, huv₂, h2⟩
  have hu₁ : u₁ = 1 - v₁ := by linarith
  have hu₂ : u₂ = 1 - v₂ := by linarith
  subst hu₁ hu₂
  simp only [Complex.real_smul] at h1 h2
  have hdiff : z₂ - z₁ = ((v₂ - v₁ : ℝ) : ℂ) * (b - a) := by
    rw [← h1, ← h2]
    push_cast
    ring
  have hv_ne : v₂ - v₁ ≠ 0 := by
    intro h0
    apply hne
    have h0' : z₂ - z₁ = 0 := by
      rw [hdiff, h0]
      simp
    exact (sub_eq_zero.mp h0').symm
  refine ⟨-v₁ / (v₂ - v₁), (1 - v₁) / (v₂ - v₁), ?_, ?_, ?_⟩
  · intro heq
    have hmul : -v₁ = 1 - v₁ := by
      have := congrArg (fun x : ℝ => x * (v₂ - v₁)) heq
      field_simp [hv_ne] at this
      linarith
    linarith
  · have hv_neC : ((v₂ : ℂ) - (v₁ : ℂ)) ≠ 0 := by
      exact_mod_cast hv_ne
    rw [hdiff, ← h1]
    push_cast
    field_simp [hv_neC]
    ring
  · have hv_neC : ((v₂ : ℂ) - (v₁ : ℂ)) ≠ 0 := by
      exact_mod_cast hv_ne
    rw [hdiff, ← h1]
    push_cast
    field_simp [hv_neC]
    ring

private lemma chord_inter_subsingleton {a b c d : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hne_seg : segment ℝ a b ≠ segment ℝ c d) :
    (segment ℝ a b ∩ segment ℝ c d).Subsingleton := by
  intro z₁ hz₁ z₂ hz₂
  by_contra hne
  obtain ⟨s₁, s₂, hs_ne, ha_eq, hb_eq⟩ := endpoints_on_line hne hz₁.1 hz₂.1
  obtain ⟨t₁, t₂, ht_ne, hc_eq, hd_eq⟩ := endpoints_on_line hne hz₁.2 hz₂.2
  let w : ℂ := z₂ - z₁
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hA : Complex.normSq w ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hw_ne)
  have hquad : ∀ (t : ℝ), ‖z₁ + (t : ℂ) * w‖ = 1 →
      Complex.normSq w * t ^ 2 +
        (2 * (z₁.re * w.re + z₁.im * w.im)) * t +
        (Complex.normSq z₁ - 1) = 0 := by
    intro t ht
    have hns : Complex.normSq (z₁ + (t : ℂ) * w) = 1 := by
      rw [Complex.normSq_eq_norm_sq, ht]
      norm_num
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hns ⊢
    linarith
  have hs₁ := hquad s₁ (ha_eq ▸ ha)
  have hs₂ := hquad s₂ (hb_eq ▸ hb)
  have ht₁ := hquad t₁ (hc_eq ▸ hc)
  have ht₂ := hquad t₂ (hd_eq ▸ hd)
  have htc := quadratic_at_most_two hA hs_ne hs₁ hs₂ ht₁
  have htd := quadratic_at_most_two hA hs_ne hs₁ hs₂ ht₂
  rcases htc with rfl | rfl <;> rcases htd with h | h
  · exact ht_ne h.symm
  · subst h
    have hca : c = a := hc_eq.trans ha_eq.symm
    have hdb : d = b := hd_eq.trans hb_eq.symm
    exact hne_seg (by rw [hca, hdb])
  · subst h
    have hcb : c = b := hc_eq.trans hb_eq.symm
    have hda : d = a := hd_eq.trans ha_eq.symm
    exact hne_seg (by rw [hcb, hda, segment_symm])
  · exact ht_ne h.symm

private lemma intersections_finite {n : ℕ} (hn : n ≠ 0) :
    (OMA.S_mo_460463.intersections n).Finite := by
  let C : Set (Set ℂ) := {s : Set ℂ | OMA.S_mo_460463.IsChord n s}
  have hC : C.Finite := chords_finite hn
  have hunion : (⋃ p ∈ C ×ˢ C, if p.1 ≠ p.2 then p.1 ∩ p.2 else ∅).Finite := by
    refine (hC.prod hC).biUnion ?_
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    split_ifs with hne
    · rcases hs with ⟨a, b, ha, hb, rfl⟩
      rcases ht with ⟨c, d, hc, hd, rfl⟩
      exact (chord_inter_subsingleton
        (norm_eq_one_of_pow_eq_one hn ha)
        (norm_eq_one_of_pow_eq_one hn hb)
        (norm_eq_one_of_pow_eq_one hn hc)
        (norm_eq_one_of_pow_eq_one hn hd) hne).finite
    · exact finite_empty
  refine hunion.subset ?_
  rintro z ⟨_, s, t, hs, ht, hne, hzs, hzt⟩
  exact mem_biUnion (⟨hs, ht⟩ : (s, t) ∈ C ×ˢ C) (by simp [hne, hzs, hzt])

private lemma intersections_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (OMA.S_mo_460463.intersections n).Nonempty := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hω_pow : ω ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    have hmul : (n : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hn0]
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hω_ne : ω ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
    have hkn : (1 : ℂ) = (k : ℂ) * (n : ℂ) := by
      have hmul := congrArg (fun z : ℂ => z * (n : ℂ)) hk
      have hlhs : 2 * Real.pi * Complex.I / (n : ℂ) * (n : ℂ) = 2 * Real.pi * Complex.I := by
        field_simp [hn0]
      rw [hlhs] at hmul
      have hfac : (2 * Real.pi * Complex.I) * (1 - (k : ℂ) * (n : ℂ)) = 0 := by
        linear_combination hmul
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd h h2piI
      · exact sub_eq_zero.mp h
    have hkn_int : (1 : ℤ) = k * (n : ℤ) := by
      exact_mod_cast hkn
    have hn_int : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have hk_cases : k ≤ 0 ∨ 1 ≤ k := by omega
    rcases hk_cases with hk0 | hk1 <;> nlinarith
  refine ⟨1, ?_, segment ℝ (1 : ℂ) 1, segment ℝ (1 : ℂ) ω,
    ⟨1, 1, one_pow n, one_pow n, rfl⟩,
    ⟨1, ω, one_pow n, hω_pow, rfl⟩,
    ?_, left_mem_segment ℝ 1 1, left_mem_segment ℝ 1 ω⟩
  · simp [OMA.S_mo_460463.disk]
  · intro heq
    have hmem : ω ∈ segment ℝ (1 : ℂ) 1 := heq ▸ right_mem_segment ℝ 1 ω
    rw [segment_same] at hmem
    exact hω_ne hmem

end OMA_mo_460463_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460463.main) := by
  rintro ⟨density, _, hprob, _, hlim⟩
  let μ : Measure ℂ := volume.withDensity density
  have : IsProbabilityMeasure μ := hprob
  let S : Set ℂ := ⋃ (n : ℕ) (_ : 1 ≤ n), OMA.S_mo_460463.intersections n
  have hS_count : S.Countable := by
    refine countable_iUnion fun n => countable_iUnion fun hn => ?_
    exact (OMA_mo_460463_Proof.intersections_finite (by omega)).countable
  have hvolS : volume S = 0 := hS_count.measure_zero volume
  have hμS : μ S = 0 := by
    exact withDensity_absolutelyContinuous volume density hvolS
  have hμS_lt : μ S < (1 / 2 : ℝ≥0∞) := by
    rw [hμS]
    norm_num
  obtain ⟨U, hSU, hU_open, hμU_lt⟩ :=
    Measure.OuterRegular.outerRegular (μ := μ) hS_count.measurableSet (1 / 2 : ℝ≥0∞) hμS_lt
  have hμ_inter_lt : μ (U ∩ OMA.S_mo_460463.disk) < (1 / 2 : ℝ≥0∞) :=
    lt_of_le_of_lt (measure_mono inter_subset_left) hμU_lt
  have htoReal_lt : (μ (U ∩ OMA.S_mo_460463.disk)).toReal < 1 := by
    have hlt_one : μ (U ∩ OMA.S_mo_460463.disk) < 1 :=
      lt_trans hμ_inter_lt (by norm_num)
    have hne_top : μ (U ∩ OMA.S_mo_460463.disk) ≠ ⊤ := ne_top_of_lt hlt_one
    have hto := (ENNReal.toReal_lt_toReal hne_top ENNReal.one_ne_top).mpr hlt_one
    simpa using hto
  have hprop_ev :
      ∀ᶠ n : ℕ in atTop, OMA.S_mo_460463.proportion n (U ∩ OMA.S_mo_460463.disk) = 1 := by
    rw [eventually_atTop]
    refine ⟨2, fun n hn => ?_⟩
    have hfin := OMA_mo_460463_Proof.intersections_finite (by omega : n ≠ 0)
    have hne := OMA_mo_460463_Proof.intersections_nonempty hn
    have hsub : OMA.S_mo_460463.intersections n ⊆ U ∩ OMA.S_mo_460463.disk := by
      intro z hz
      refine ⟨hSU ?_, hz.1⟩
      exact mem_iUnion₂.mpr ⟨n, by omega, hz⟩
    have hinter : OMA.S_mo_460463.intersections n ∩ (U ∩ OMA.S_mo_460463.disk) =
        OMA.S_mo_460463.intersections n := inter_eq_left.mpr hsub
    have hcard_pos : 0 < (OMA.S_mo_460463.intersections n).ncard :=
      (Set.ncard_pos hfin).mpr hne
    have hcard_ne : ((OMA.S_mo_460463.intersections n).ncard : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt hcard_pos)
    simp only [OMA.S_mo_460463.proportion, hinter]
    exact div_self hcard_ne
  have htend1 :
      Tendsto (fun n : ℕ => OMA.S_mo_460463.proportion n (U ∩ OMA.S_mo_460463.disk))
        atTop (nhds (1 : ℝ)) :=
    tendsto_const_nhds.congr' (hprop_ev.mono fun _ h => h.symm)
  have heq : (1 : ℝ) = (μ (U ∩ OMA.S_mo_460463.disk)).toReal :=
    tendsto_nhds_unique htend1 (hlim U hU_open)
  linarith
