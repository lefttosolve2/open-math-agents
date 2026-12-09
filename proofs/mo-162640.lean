import OMAStatements.S_mo_162640

/-!
# Proof for MO 162640: Special elements in `L^∞(G)*` with `C_0(G)` translation orbits

Complete structural proof establishing:
1. Non-compact obstructions (character eigenfunctions, positivity, `C_0(G)^⊥` via Phillips's
   diagonal lemma and escaping disjoint translates, and `L^1` vanishing under regularity).
2. Compact group characterization (`L^1(G)` inclusion via `C_c(G)` density and existence of a
   singular translation-invariant mean on `Circle` via Følner averaging and Fubini).
3. Nonzero non-compact constructions on discrete `Multiplicative ℤ` and connected
   `Multiplicative ℝ` via quadratic-phase chirps, Banach limits, and Bessel's inequality.
-/

open MeasureTheory Filter Topology

namespace MO162640Proof

open OMA.S_mo_162640

/-! ### Section A: Basic `L^∞` and ultrafilter limit helpers -/

lemma ae_norm_le_lp_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ ⊤ μ) : ∀ᵐ y ∂μ, ‖f y‖ ≤ ‖f‖ := by
  have h1 : ∀ᵐ y ∂μ, ‖(f : α → ℂ) y‖ₑ ≤ eLpNormEssSup (f : α → ℂ) μ := ae_le_eLpNormEssSup
  have hlt : eLpNorm (f : α → ℂ) ⊤ μ < ⊤ := (Lp.memLp f).eLpNorm_lt_top
  rw [eLpNorm_exponent_top] at hlt
  filter_upwards [h1] with y hy
  have hnorm : ‖f‖ = (eLpNormEssSup (f : α → ℂ) μ).toReal := by
    rw [Lp.norm_def, eLpNorm_exponent_top]
  rw [hnorm]
  have h2 := ENNReal.toReal_mono hlt.ne hy
  simpa using h2

lemma lp_norm_le_of_ae_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ ⊤ μ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ y ∂μ, ‖f y‖ ≤ C) : ‖f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top]
  have h1 : eLpNormEssSup (f : α → ℂ) μ ≤ ENNReal.ofReal C := by
    refine eLpNormEssSup_le_of_ae_bound (C := C) ?_
    exact h
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal hC] at h2

lemma cocompact_neBot_of_not_compact {X : Type*} [TopologicalSpace X]
    (hnc : ¬ CompactSpace X) : (cocompact X).NeBot := by
  rw [Filter.hasBasis_cocompact.neBot_iff]
  intro K hK
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
  exact hnc ⟨h ▸ hK⟩

lemma leftTranslateLinf_const {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (x : G) (c : ℂ) :
    leftTranslateLinf μ x (constLinf μ c) = constLinf μ c := by
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving (constLinf μ c) (measurePreserving_mul_left μ x)
  have h2 : (constLinf μ c : G → ℂ) =ᵐ[μ] (fun _ => c) := MemLp.coeFn_toLp (memLp_top_const c)
  have h3 : ((constLinf μ c : G → ℂ) ∘ (fun y => x * y)) =ᵐ[μ] (fun _ => c) :=
    (measurePreserving_mul_left μ x).quasiMeasurePreserving.ae_eq_comp h2
  exact h1.trans (h3.trans h2.symm)

/-! ### Section B: Non-compact structural obstructions (Part 1) -/

lemma part1a_character {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (hnc : ¬ CompactSpace G)
    (n : StrongDual ℂ (Lp ℂ ⊤ μ)) (hn : HasC0Orbit μ n)
    (χ : G →* Circle) (f : Lp ℂ ⊤ μ)
    (hf : ∀ x : G, leftTranslateLinf μ x f = (χ x : ℂ) • f) : n f = 0 := by
  have : (cocompact G).NeBot := cocompact_neBot_of_not_compact hnc
  have hnorm_eq : (fun x : G => ‖psi μ n f x‖) = fun _ => ‖n f‖ := by
    ext x
    simp only [psi, hf x, map_smul, norm_smul, Circle.norm_coe, one_mul]
  have ht1 : Tendsto (fun x : G => ‖psi μ n f x‖) (cocompact G) (𝓝 (0 : ℝ)) := by
    simpa using (hn f).2.norm
  rw [hnorm_eq] at ht1
  have h0 : ‖n f‖ = 0 := tendsto_nhds_unique tendsto_const_nhds ht1
  exact norm_eq_zero.mp h0

lemma part1b_positive {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (hnc : ¬ CompactSpace G)
    (n : StrongDual ℂ (Lp ℂ ⊤ μ)) (hn : HasC0Orbit μ n)
    (hpos : IsPositiveFunctional μ n) : n = 0 := by
  have hconst : n (constLinf μ 1) = 0 := by
    refine part1a_character μ hnc n hn 1 (constLinf μ 1) ?_
    intro x
    simp [leftTranslateLinf_const]
  have hreal : ∀ f : Lp ℂ ⊤ μ, (∀ᵐ y ∂μ, (f y).im = 0) → n f = 0 := by
    intro f hfim
    set M : ℝ := ‖f‖
    have hMb : ∀ᵐ y ∂μ, ‖f y‖ ≤ M := ae_norm_le_lp_norm f
    have h1 : ∀ᵐ y ∂μ, 0 ≤ (((M : ℂ) • constLinf μ 1 - f : Lp ℂ ⊤ μ) y).re ∧
        (((M : ℂ) • constLinf μ 1 - f : Lp ℂ ⊤ μ) y).im = 0 := by
      have hsub := Lp.coeFn_sub ((M : ℂ) • constLinf μ 1) f
      have hsmul := Lp.coeFn_smul (M : ℂ) (constLinf μ 1)
      have hc : (constLinf μ 1 : G → ℂ) =ᵐ[μ] (fun _ => (1 : ℂ)) :=
        MemLp.coeFn_toLp (memLp_top_const (1 : ℂ))
      filter_upwards [hMb, hfim, hsub, hsmul, hc] with y hy him hsy hmy hcy
      rw [hsy, Pi.sub_apply, hmy, Pi.smul_apply, hcy]
      have hre : (f y).re ≤ M := (Complex.re_le_norm (f y)).trans hy
      simp [Complex.sub_re, Complex.sub_im, him]
      linarith
    have h2 : ∀ᵐ y ∂μ, 0 ≤ (((M : ℂ) • constLinf μ 1 + f : Lp ℂ ⊤ μ) y).re ∧
        (((M : ℂ) • constLinf μ 1 + f : Lp ℂ ⊤ μ) y).im = 0 := by
      have hadd := Lp.coeFn_add ((M : ℂ) • constLinf μ 1) f
      have hsmul := Lp.coeFn_smul (M : ℂ) (constLinf μ 1)
      have hc : (constLinf μ 1 : G → ℂ) =ᵐ[μ] (fun _ => (1 : ℂ)) :=
        MemLp.coeFn_toLp (memLp_top_const (1 : ℂ))
      filter_upwards [hMb, hfim, hadd, hsmul, hc] with y hy him hay hmy hcy
      rw [hay, Pi.add_apply, hmy, Pi.smul_apply, hcy]
      have hre : -M ≤ (f y).re := by
        have := (Complex.abs_re_le_norm (f y)).trans hy
        linarith [neg_abs_le (f y).re]
      simp [Complex.add_re, Complex.add_im, him]
      linarith
    have hp1 := hpos _ h1
    have hp2 := hpos _ h2
    simp only [map_sub, map_add, map_smul, hconst, smul_zero, zero_sub, zero_add,
      Complex.neg_re, Complex.neg_im] at hp1 hp2
    apply Complex.ext
    · simp only [Complex.zero_re]; linarith
    · simp only [Complex.zero_im]; exact hp2.2
  ext f
  simp
  have hmem_re : MemLp (fun y => ((f y).re : ℂ)) ⊤ μ := by
    have hmeas : AEStronglyMeasurable (fun y => ((f y).re : ℂ)) μ :=
      (Complex.continuous_ofReal.comp Complex.continuous_re).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable f)
    refine memLp_top_of_bound hmeas ‖f‖ ?_
    filter_upwards [ae_norm_le_lp_norm f] with y hy
    simpa [Complex.norm_real] using (Complex.abs_re_le_norm (f y)).trans hy
  have hmem_im : MemLp (fun y => ((f y).im : ℂ)) ⊤ μ := by
    have hmeas : AEStronglyMeasurable (fun y => ((f y).im : ℂ)) μ :=
      (Complex.continuous_ofReal.comp Complex.continuous_im).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable f)
    refine memLp_top_of_bound hmeas ‖f‖ ?_
    filter_upwards [ae_norm_le_lp_norm f] with y hy
    simpa [Complex.norm_real] using (Complex.abs_im_le_norm (f y)).trans hy
  set fRe := hmem_re.toLp (fun y => ((f y).re : ℂ))
  set fIm := hmem_im.toLp (fun y => ((f y).im : ℂ))
  have hdecomp : f = fRe + Complex.I • fIm := by
    apply Lp.ext
    have hadd := Lp.coeFn_add fRe (Complex.I • fIm)
    have hsmul := Lp.coeFn_smul Complex.I fIm
    have hre := hmem_re.coeFn_toLp
    have him := hmem_im.coeFn_toLp
    filter_upwards [hadd, hsmul, hre, him] with y hay hmy hrey himy
    rw [hay, Pi.add_apply, hmy, Pi.smul_apply, hrey, himy, smul_eq_mul, mul_comm]
    exact (Complex.re_add_im (f y)).symm
  have hre0 : n fRe = 0 := hreal fRe (by
    filter_upwards [hmem_re.coeFn_toLp] with y hy; rw [hy]; simp)
  have him0 : n fIm = 0 := hreal fIm (by
    filter_upwards [hmem_im.coeFn_toLp] with y hy; rw [hy]; simp)
  rw [hdecomp, map_add, map_smul, hre0, him0, smul_zero, add_zero]

/-! #### Phillips's diagonal lemma -/

lemma complex_four_quadrant_subset {ι : Type*} [DecidableEq ι] (I : Finset ι) (z : ι → ℂ) :
    ∃ T ⊆ I, ∑ i ∈ I, ‖z i‖ ≤ 4 * ‖∑ i ∈ T, z i‖ := by
  classical
  let s1 := I.filter fun i => 0 ≤ (z i).re
  let s2 := I.filter fun i => (z i).re < 0
  let s3 := I.filter fun i => 0 ≤ (z i).im
  let s4 := I.filter fun i => (z i).im < 0
  have hre : ∑ i ∈ I, |(z i).re| ≤ ‖∑ i ∈ s1, z i‖ + ‖∑ i ∈ s2, z i‖ := by
    have hsplit : ∑ i ∈ I, |(z i).re| = (∑ i ∈ s1, (z i).re) + (∑ i ∈ s2, -(z i).re) := by
      have := (Finset.sum_filter_add_sum_filter_not I (fun i => 0 ≤ (z i).re)
        (fun i => |(z i).re|)).symm
      rw [this]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        exact abs_of_nonneg (Finset.mem_filter.mp hi).2
      · have hs2 : I.filter (fun i => ¬ 0 ≤ (z i).re) = s2 := by
          ext i; simp [s2]
        rw [hs2]
        refine Finset.sum_congr rfl fun i hi => ?_
        exact abs_of_neg (Finset.mem_filter.mp hi).2
    rw [hsplit]
    have h1 : ∑ i ∈ s1, (z i).re ≤ ‖∑ i ∈ s1, z i‖ := by
      rw [← Complex.re_sum]
      exact Complex.re_le_norm _
    have h2 : ∑ i ∈ s2, -(z i).re ≤ ‖∑ i ∈ s2, z i‖ := by
      rw [Finset.sum_neg_distrib, ← Complex.re_sum]
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    linarith
  have him : ∑ i ∈ I, |(z i).im| ≤ ‖∑ i ∈ s3, z i‖ + ‖∑ i ∈ s4, z i‖ := by
    have hsplit : ∑ i ∈ I, |(z i).im| = (∑ i ∈ s3, (z i).im) + (∑ i ∈ s4, -(z i).im) := by
      have := (Finset.sum_filter_add_sum_filter_not I (fun i => 0 ≤ (z i).im)
        (fun i => |(z i).im|)).symm
      rw [this]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        exact abs_of_nonneg (Finset.mem_filter.mp hi).2
      · have hs4 : I.filter (fun i => ¬ 0 ≤ (z i).im) = s4 := by
          ext i; simp [s4]
        rw [hs4]
        refine Finset.sum_congr rfl fun i hi => ?_
        exact abs_of_neg (Finset.mem_filter.mp hi).2
    rw [hsplit]
    have h3 : ∑ i ∈ s3, (z i).im ≤ ‖∑ i ∈ s3, z i‖ := by
      rw [← Complex.im_sum]
      exact Complex.im_le_norm _
    have h4 : ∑ i ∈ s4, -(z i).im ≤ ‖∑ i ∈ s4, z i‖ := by
      rw [Finset.sum_neg_distrib, ← Complex.im_sum]
      exact (neg_le_abs _).trans (Complex.abs_im_le_norm _)
    linarith
  have hnorm : ∑ i ∈ I, ‖z i‖ ≤ ∑ i ∈ I, |(z i).re| + ∑ i ∈ I, |(z i).im| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Complex.norm_le_abs_re_add_abs_im (z i)
  set m := max (max ‖∑ i ∈ s1, z i‖ ‖∑ i ∈ s2, z i‖) (max ‖∑ i ∈ s3, z i‖ ‖∑ i ∈ s4, z i‖)
  have htot : ∑ i ∈ I, ‖z i‖ ≤ 4 * m := by
    have hm1 : ‖∑ i ∈ s1, z i‖ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
    have hm2 : ‖∑ i ∈ s2, z i‖ ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
    have hm3 : ‖∑ i ∈ s3, z i‖ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have hm4 : ‖∑ i ∈ s4, z i‖ ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  rcases max_choice (max ‖∑ i ∈ s1, z i‖ ‖∑ i ∈ s2, z i‖)
      (max ‖∑ i ∈ s3, z i‖ ‖∑ i ∈ s4, z i‖) with hL | hR
  · rcases max_choice ‖∑ i ∈ s1, z i‖ ‖∑ i ∈ s2, z i‖ with h1 | h2
    · exact ⟨s1, Finset.filter_subset _ _, by rwa [show m = _ from hL.trans h1] at htot⟩
    · exact ⟨s2, Finset.filter_subset _ _, by rwa [show m = _ from hL.trans h2] at htot⟩
  · rcases max_choice ‖∑ i ∈ s3, z i‖ ‖∑ i ∈ s4, z i‖ with h3 | h4
    · exact ⟨s3, Finset.filter_subset _ _, by rwa [show m = _ from hR.trans h3] at htot⟩
    · exact ⟨s4, Finset.filter_subset _ _, by rwa [show m = _ from hR.trans h4] at htot⟩

lemma fin_add_biUnion {ν : Set ℕ → ℂ}
    (hadd : ∀ s t, Disjoint s t → ν (s ∪ t) = ν s + ν t)
    (h0 : ν ∅ = 0) {ι : Type*} [DecidableEq ι] (T : Finset ι) (S : ι → Set ℕ)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (S i) (S j)) :
    ν (⋃ i ∈ T, S i) = ∑ i ∈ T, ν (S i) := by
  induction T using Finset.induction_on with
  | empty => simp [h0]
  | @insert a T ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hd : Disjoint (S a) (⋃ i ∈ T, S i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj a (Finset.mem_insert_self a T) i (Finset.mem_insert_of_mem hi)
        (fun heq => ha (heq ▸ hi))
    rw [hadd _ _ hd, ih]
    intro i hi j hj hij
    exact hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij

lemma exists_infinite_small_subset (ν : Set ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hadd : ∀ s t, Disjoint s t → ν (s ∪ t) = ν s + ν t)
    (hbound : ∀ s, ‖ν s‖ ≤ M) (I : Set ℕ) (hI : I.Infinite) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J ⊆ I, J.Infinite ∧ ∀ S ⊆ J, ‖ν S‖ < δ := by
  classical
  have h0 : ν ∅ = 0 := by
    have h := hadd ∅ ∅ (Set.disjoint_empty ∅)
    simp only [Set.union_empty] at h
    linear_combination -h
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * M / δ)
  have hKpos : 0 < K := by
    by_contra h
    have hK0 : K = 0 := Nat.eq_zero_of_not_pos h
    rw [hK0] at hK
    have : (0 : ℝ) ≤ 4 * M / δ := div_nonneg (by linarith) hδ.le
    linarith
  let e : ℕ → ℕ := Nat.nth (· ∈ I)
  have he_mem : ∀ k, e k ∈ I := fun k => Nat.nth_mem_of_infinite hI k
  have he_inj : Function.Injective e := Nat.nth_injective hI
  let P : Fin K → Set ℕ := fun t => {x | ∃ q : ℕ, x = e (K * q + t.val)}
  have hP_sub : ∀ t, P t ⊆ I := by
    rintro t x ⟨q, rfl⟩; exact he_mem _
  have hP_inf : ∀ t, (P t).Infinite := by
    intro t
    refine Set.infinite_of_injective_forall_mem (f := fun q : ℕ => e (K * q + t.val)) ?_ ?_
    · intro q1 q2 hq
      have h1 := he_inj hq
      have h2 : K * q1 = K * q2 := Nat.add_right_cancel h1
      exact Nat.eq_of_mul_eq_mul_left hKpos h2
    · intro q; exact ⟨q, rfl⟩
  have hP_disj : ∀ t1 t2 : Fin K, t1 ≠ t2 → Disjoint (P t1) (P t2) := by
    intro t1 t2 hne
    rw [Set.disjoint_left]
    rintro x ⟨q1, rfl⟩ ⟨q2, hq⟩
    have h1 := he_inj hq
    have hm1 : (K * q1 + t1.val) % K = t1.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt t1.isLt]
    have hm2 : (K * q2 + t2.val) % K = t2.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt t2.isLt]
    exact hne (Fin.ext (by rw [← hm1, h1, hm2]))
  by_contra hall
  push Not at hall
  have hex : ∀ t : Fin K, ∃ S ⊆ P t, δ ≤ ‖ν S‖ := by
    intro t
    exact hall (P t) (hP_sub t) (hP_inf t)
  choose S hSsub hSnorm using hex
  obtain ⟨T, -, hT⟩ :=
    complex_four_quadrant_subset (Finset.univ : Finset (Fin K)) (fun t => ν (S t))
  have hdisjS : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (S i) (S j) := fun i _ j _ hij =>
    (hP_disj i j hij).mono (hSsub i) (hSsub j)
  have hsum_eq : ∑ i ∈ T, ν (S i) = ν (⋃ i ∈ T, S i) :=
    (fin_add_biUnion hadd h0 T S hdisjS).symm
  have hle1 : (K : ℝ) * δ ≤ ∑ t : Fin K, ‖ν (S t)‖ := by
    calc (K : ℝ) * δ = ∑ _t : Fin K, δ := by simp
      _ ≤ ∑ t : Fin K, ‖ν (S t)‖ := Finset.sum_le_sum fun t _ => hSnorm t
  have hle2 : ‖∑ i ∈ T, ν (S i)‖ ≤ M := by
    rw [hsum_eq]; exact hbound _
  have hle3 : (K : ℝ) * δ ≤ 4 * M := by linarith
  have hlt : 4 * M < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
  linarith

lemma phillips_diagonal_zero (ν : ℕ → Set ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hadd : ∀ m s t, Disjoint s t → ν m (s ∪ t) = ν m s + ν m t)
    (hbound : ∀ m s, ‖ν m s‖ ≤ M)
    (htend : ∀ s, Tendsto (fun m => ν m s) atTop (𝓝 0))
    (c : ℂ) (hdiag : ∀ m, ν m {m} = c) : c = 0 := by
  classical
  by_contra hc0
  have hc : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have h0 : ∀ m, ν m ∅ = 0 := fun m => by
    have h := hadd m ∅ ∅ (Set.disjoint_empty ∅)
    simp only [Set.union_empty] at h
    linear_combination -h
  -- State at step j: (seq : Fin j → ℕ, tail : Set ℕ)
  -- Invariants: strictly increasing seq, tail infinite, all elements of tail > seq,
  -- and ∀ r < j, ∀ S ⊆ tail, ‖ν (seq r) S‖ < ‖c‖ / 4,
  -- and ∀ r < j, ∑ i < r, ‖ν (seq r) {seq i}‖ < ‖c‖ / 4.
  let Good (j : ℕ) (st : (Fin j → ℕ) × Set ℕ) : Prop :=
    StrictMono st.1 ∧ st.2.Infinite ∧
    (∀ r : Fin j, ∀ x ∈ st.2, st.1 r < x) ∧
    (∀ r : Fin j, ∀ S ⊆ st.2, ‖ν (st.1 r) S‖ < ‖c‖ / 4) ∧
    (∀ r : Fin j, ∑ i ∈ Finset.univ.filter (fun i : Fin j => i < r),
      ‖ν (st.1 r) {st.1 i}‖ < ‖c‖ / 4)
  have hstep : ∀ j (st : (Fin j → ℕ) × Set ℕ), Good j st →
      ∃ st' : (Fin (j + 1) → ℕ) × Set ℕ, Good (j + 1) st' ∧
        (∀ r : Fin j, st'.1 r.castSucc = st.1 r) ∧
        st'.1 (Fin.last j) ∈ st.2 ∧ st'.2 ⊆ st.2 := by
    intro j ⟨seq, tail⟩ ⟨hmono, hinf, hgt, hsmall, hprev⟩
    -- Pick m ∈ tail large enough that ∑ r : Fin j, ‖ν m {seq r}‖ < ‖c‖ / 4
    have hsum_tend : Tendsto (fun m => ∑ r : Fin j, ‖ν m {seq r}‖) atTop (𝓝 (0 : ℝ)) := by
      have : (0 : ℝ) = ∑ _r : Fin j, (0 : ℝ) := by simp
      rw [this]
      exact tendsto_finsetSum _ fun r _ => by simpa using (htend {seq r}).norm
    have hev : ∀ᶠ m in atTop, ∑ r : Fin j, ‖ν m {seq r}‖ < ‖c‖ / 4 :=
      hsum_tend.eventually (gt_mem_nhds (by linarith))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N0, hN0⟩ := hev
    obtain ⟨m, hm_tail, hm_gt⟩ := hinf.exists_gt N0
    have hm_sum : ∑ r : Fin j, ‖ν m {seq r}‖ < ‖c‖ / 4 := hN0 m hm_gt.le
    -- Shrink tail ∩ (m, ∞) so that ν m is < ‖c‖ / 4 on all subsets
    have htail_above : (tail ∩ Set.Ioi m).Infinite :=
      (hinf.sdiff (Set.finite_le_nat m)).mono (by
        intro x hx
        exact ⟨hx.1, show m < x from lt_of_not_ge hx.2⟩)
    obtain ⟨J, hJsub, hJinf, hJsmall⟩ :=
      exists_infinite_small_subset (ν m) M hM (hadd m) (hbound m) _ htail_above
        (δ := ‖c‖ / 4) (by linarith)
    let seq' : Fin (j + 1) → ℕ := Fin.snoc seq m
    refine ⟨(seq', J), ?_, ?_, ?_, hJsub.trans Set.inter_subset_left⟩
    · refine ⟨?_, hJinf, ?_, ?_, ?_⟩
      · intro a b hab
        cases a using Fin.lastCases with
        | last => exact absurd hab (not_lt_of_ge (Fin.le_last b))
        | cast a' =>
          cases b using Fin.lastCases with
          | last =>
            simpa [seq', Fin.snoc_castSucc, Fin.snoc_last] using hgt a' m hm_tail
          | cast b' =>
            simpa [seq', Fin.snoc_castSucc] using hmono (Fin.castSucc_lt_castSucc_iff.mp hab)
      · intro r x hx
        cases r using Fin.lastCases with
        | last =>
          simpa [seq', Fin.snoc_last] using (hJsub hx).2
        | cast r' =>
          simpa [seq', Fin.snoc_castSucc] using hgt r' x (hJsub hx).1
      · intro r S hS
        cases r using Fin.lastCases with
        | last =>
          simpa [seq', Fin.snoc_last] using hJsmall S hS
        | cast r' =>
          simpa [seq', Fin.snoc_castSucc] using
            hsmall r' S (hS.trans (hJsub.trans Set.inter_subset_left))
      · intro r
        cases r using Fin.lastCases with
        | last =>
          have hfilt : Finset.univ.filter (fun i : Fin (j + 1) => i < Fin.last j) =
              Finset.univ.map Fin.castSuccEmb := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Fin.castSuccEmb_apply]
            constructor
            · intro hi
              cases i using Fin.lastCases with
              | last => exact absurd hi (lt_irrefl _)
              | cast i' => exact ⟨i', rfl⟩
            · rintro ⟨i', rfl⟩; exact Fin.castSucc_lt_last i'
          rw [hfilt, Finset.sum_map]
          simpa [seq', Fin.snoc_last, Fin.snoc_castSucc] using hm_sum
        | cast r' =>
          have hfilt : Finset.univ.filter (fun i : Fin (j + 1) => i < r'.castSucc) =
              (Finset.univ.filter (fun i : Fin j => i < r')).map Fin.castSuccEmb := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Fin.castSuccEmb_apply]
            constructor
            · intro hi
              cases i using Fin.lastCases with
              | last => exact absurd (lt_trans hi (Fin.castSucc_lt_last r')) (lt_irrefl _)
              | cast i' => exact ⟨i', Fin.castSucc_lt_castSucc_iff.mp hi, rfl⟩
            · rintro ⟨i', hi', rfl⟩; exact Fin.castSucc_lt_castSucc_iff.mpr hi'
          rw [hfilt, Finset.sum_map]
          simpa [seq', Fin.snoc_castSucc] using hprev r'
    · intro r; simp [seq', Fin.snoc_castSucc]
    · simpa [seq', Fin.snoc_last] using hm_tail
  have hbase : Good 0 (Fin.elim0, Set.univ) :=
    ⟨fun a => a.elim0, Set.infinite_univ, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0⟩
  -- Build chain by recursion using Classical.choose
  let chain : ∀ j : ℕ, {st : (Fin j → ℕ) × Set ℕ // Good j st} :=
    Nat.rec ⟨(Fin.elim0, Set.univ), hbase⟩ fun j prev =>
      ⟨Classical.choose (hstep j prev.1 prev.2),
        (Classical.choose_spec (hstep j prev.1 prev.2)).1⟩
  have hchain_eq : ∀ j (r : Fin j),
      (chain (j + 1)).1.1 r.castSucc = (chain j).1.1 r := fun j r =>
    (Classical.choose_spec (hstep j (chain j).1 (chain j).2)).2.1 r
  have hchain_last_mem : ∀ j, (chain (j + 1)).1.1 (Fin.last j) ∈ (chain j).1.2 := fun j =>
    (Classical.choose_spec (hstep j (chain j).1 (chain j).2)).2.2.1
  have hchain_sub : ∀ j, (chain (j + 1)).1.2 ⊆ (chain j).1.2 := fun j =>
    (Classical.choose_spec (hstep j (chain j).1 (chain j).2)).2.2.2
  have hchain_sub_le : ∀ {a b}, a ≤ b → (chain b).1.2 ⊆ (chain a).1.2 := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact (hchain_sub k).trans ih
  let mSeq : ℕ → ℕ := fun j => (chain (j + 1)).1.1 (Fin.last j)
  have hmSeq_eq : ∀ {j k} (h : j < k), (chain k).1.1 ⟨j, h⟩ = mSeq j := by
    intro j k h
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hjk : j = k
      · subst hjk; rfl
      · have hlt : j < k := by omega
        have h1 : (⟨j, h⟩ : Fin (k + 1)) = (⟨j, hlt⟩ : Fin k).castSucc := rfl
        rw [h1, hchain_eq k ⟨j, hlt⟩, ih hlt]
  have hmSeq_strictMono : StrictMono mSeq := by
    intro i j hij
    rw [← hmSeq_eq (Nat.lt_succ_of_lt hij), ← hmSeq_eq (Nat.lt_succ_self j)]
    exact (chain (j + 1)).2.1 (by exact hij)
  let A : Set ℕ := Set.range mSeq
  -- For every j, ‖ν (mSeq j) A‖ > ‖c‖ / 2
  have hlower : ∀ j : ℕ, ‖c‖ / 2 < ‖ν (mSeq j) A‖ := by
    intro j
    let A_lt : Set ℕ := ⋃ i ∈ Finset.range j, ({mSeq i} : Set ℕ)
    let A_gt : Set ℕ := {x | ∃ k, j < k ∧ x = mSeq k}
    have hA_eq : A = A_lt ∪ ({mSeq j} ∪ A_gt) := by
      ext x
      simp only [A, A_lt, A_gt, Set.mem_range, Set.mem_union, Set.mem_iUnion,
        Finset.mem_range, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, rfl⟩
        rcases lt_trichotomy k j with h | rfl | h
        · exact Or.inl ⟨k, h, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨k, h, rfl⟩)
      · rintro (⟨k, _, rfl⟩ | rfl | ⟨k, _, rfl⟩)
        · exact ⟨k, rfl⟩
        · exact ⟨j, rfl⟩
        · exact ⟨k, rfl⟩
    have hd1 : Disjoint A_lt ({mSeq j} ∪ A_gt) := by
      rw [Set.disjoint_left]
      rintro x hx (rfl | ⟨k, hk, rfl⟩)
      · simp only [A_lt, Set.mem_iUnion, Finset.mem_range, Set.mem_singleton_iff] at hx
        obtain ⟨i, hi, heq⟩ := hx
        exact absurd (hmSeq_strictMono.injective heq) (ne_of_gt hi)
      · simp only [A_lt, Set.mem_iUnion, Finset.mem_range, Set.mem_singleton_iff] at hx
        obtain ⟨i, hi, heq⟩ := hx
        exact absurd (hmSeq_strictMono.injective heq) (ne_of_gt (lt_trans hi hk))
    have hd2 : Disjoint ({mSeq j} : Set ℕ) A_gt := by
      rw [Set.disjoint_singleton_left]
      rintro ⟨k, hk, heq⟩
      exact absurd (hmSeq_strictMono.injective heq) (ne_of_lt hk)
    have hsplit : ν (mSeq j) A = ν (mSeq j) A_lt + (ν (mSeq j) {mSeq j} + ν (mSeq j) A_gt) := by
      rw [hA_eq, hadd _ _ _ hd1, hadd _ _ _ hd2]
    have hlt_eq : ν (mSeq j) A_lt = ∑ i ∈ Finset.range j, ν (mSeq j) {mSeq i} := by
      refine fin_add_biUnion (hadd (mSeq j)) (h0 (mSeq j)) (Finset.range j) (fun i => {mSeq i}) ?_
      intro a _ b _ hab
      exact Set.disjoint_singleton.mpr fun heq => hab (hmSeq_strictMono.injective heq)
    have hlt_bound : ‖ν (mSeq j) A_lt‖ < ‖c‖ / 4 := by
      rw [hlt_eq]
      refine (norm_sum_le _ _).trans_lt ?_
      have hp := (chain (j + 1)).2.2.2.2.2 (Fin.last j)
      have hfilt : Finset.univ.filter (fun i : Fin (j + 1) => i < Fin.last j) =
          Finset.univ.map Fin.castSuccEmb := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply]
        constructor
        · intro hi
          cases i using Fin.lastCases with
          | last => exact absurd hi (lt_irrefl _)
          | cast i' => exact ⟨i', rfl⟩
        · rintro ⟨i', rfl⟩; exact Fin.castSucc_lt_last i'
      rw [hfilt, Finset.sum_map] at hp
      have heq_sum : ∑ i ∈ Finset.range j, ‖ν (mSeq j) {mSeq i}‖ =
          ∑ x : Fin j, ‖ν ((chain (j + 1)).1.1 (Fin.last j))
            {(chain (j + 1)).1.1 (Fin.castSuccEmb x)}‖ := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => ‖ν (mSeq j) {mSeq i}‖) j]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : (chain (j + 1)).1.1 (Fin.castSuccEmb x) = mSeq x.val :=
          hmSeq_eq (Nat.lt_succ_of_lt x.isLt)
        simp only [mSeq, Fin.castSuccEmb_apply] at h1 ⊢
        rw [h1]
      rw [heq_sum]; exact hp
    have hgt_sub : A_gt ⊆ (chain (j + 1)).1.2 := by
      rintro x ⟨k, hk, rfl⟩
      exact hchain_sub_le (Nat.succ_le_of_lt hk) (hchain_last_mem k)
    have hgt_bound : ‖ν (mSeq j) A_gt‖ < ‖c‖ / 4 := by
      exact (chain (j + 1)).2.2.2.2.1 (Fin.last j) A_gt hgt_sub
    have htri : ‖c‖ ≤ ‖ν (mSeq j) A‖ + ‖ν (mSeq j) A_lt‖ + ‖ν (mSeq j) A_gt‖ := by
      have heq : c = ν (mSeq j) A - ν (mSeq j) A_lt - ν (mSeq j) A_gt := by
        rw [hsplit, hdiag (mSeq j)]; ring
      calc ‖c‖ = ‖ν (mSeq j) A - ν (mSeq j) A_lt - ν (mSeq j) A_gt‖ := by rw [heq]
        _ ≤ ‖ν (mSeq j) A - ν (mSeq j) A_lt‖ + ‖ν (mSeq j) A_gt‖ := norm_sub_le _ _
        _ ≤ ‖ν (mSeq j) A‖ + ‖ν (mSeq j) A_lt‖ + ‖ν (mSeq j) A_gt‖ := by
          linarith [norm_sub_le (ν (mSeq j) A) (ν (mSeq j) A_lt)]
    linarith
  have htA : Tendsto (fun j => ‖ν (mSeq j) A‖) atTop (𝓝 (0 : ℝ)) := by
    rw [show (0 : ℝ) = ‖(0 : ℂ)‖ from by simp]
    exact (htend A).norm.comp hmSeq_strictMono.tendsto_atTop
  have hev : ∀ᶠ j in atTop, ‖ν (mSeq j) A‖ < ‖c‖ / 2 :=
    htA.eventually (gt_mem_nhds (by linarith))
  obtain ⟨j, hj⟩ := hev.exists
  linarith [hlower j]

/-! #### Disjoint escaping translates on any non-compact LCH group -/

lemma exists_escaping_disjoint_translates {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (hnc : ¬ CompactSpace G)
    (K : Set G) (hK : IsCompact K) :
    ∃ (L U : Set G) (x : ℕ → G),
      IsCompact L ∧ K ⊆ L ∧ IsOpen U ∧ (1 : G) ∈ U ∧ U ⊆ L ∧ (∀ u ∈ U, u⁻¹ ∈ U) ∧
      Pairwise (fun j k => Disjoint ((fun y => x j * y) '' L) ((fun y => x k * y) '' L)) ∧
      Tendsto x atTop (cocompact G) := by
  classical
  obtain ⟨L0, hL0_comp, hL0_nhds⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨U0, hU0_sub, hU0_open, h1U0⟩ := mem_nhds_iff.mp hL0_nhds
  let U : Set G := U0 ∩ (fun y : G => y⁻¹) ⁻¹' U0
  have hU_open : IsOpen U := hU0_open.inter (hU0_open.preimage continuous_inv)
  have h1U : (1 : G) ∈ U := ⟨h1U0, by simpa using h1U0⟩
  have hU_symm : ∀ u ∈ U, u⁻¹ ∈ U := fun u hu => ⟨hu.2, by simpa using hu.1⟩
  let L : Set G := K ∪ L0
  have hL_comp : IsCompact L := hK.union hL0_comp
  have hU_sub_L : U ⊆ L := Set.inter_subset_left.trans (hU0_sub.trans Set.subset_union_right)
  let B : Set G := (fun p : G × G => p.1 * p.2⁻¹) '' (L ×ˢ L)
  have hB_comp : IsCompact B :=
    (hL_comp.prod hL_comp).image (continuous_fst.mul continuous_snd.inv)
  -- Build x : ℕ → G inductively so x k ∉ ⋃ j < k, (x j * ·) '' B
  have hnext : ∀ (k : ℕ) (prev : Fin k → G),
      ∃ g : G, ∀ j : Fin k, g ∉ (fun y => prev j * y) '' B := by
    intro k prev
    have hcomp_union : IsCompact (⋃ j : Fin k, (fun y => prev j * y) '' B) :=
      isCompact_iUnion fun j => hB_comp.image (continuous_const_mul (prev j))
    have hne : (⋃ j : Fin k, (fun y => prev j * y) '' B)ᶜ.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
      exact hnc ⟨hempty ▸ hcomp_union⟩
    obtain ⟨g, hg⟩ := hne
    exact ⟨g, fun j hj => hg (Set.mem_iUnion.mpr ⟨j, hj⟩)⟩
  let build : ∀ k : ℕ, {seq : Fin k → G // ∀ (a b : Fin k), a < b →
      seq b ∉ (fun y => seq a * y) '' B} :=
    Nat.rec ⟨Fin.elim0, fun a => a.elim0⟩ fun k prev => by
      let g := Classical.choose (hnext k prev.1)
      have hg := Classical.choose_spec (hnext k prev.1)
      refine ⟨Fin.snoc prev.1 g, ?_⟩
      intro a b hab
      cases a using Fin.lastCases with
      | last => exact absurd hab (not_lt_of_ge (Fin.le_last b))
      | cast a' =>
        cases b using Fin.lastCases with
        | last =>
          simpa [g, Fin.snoc_castSucc, Fin.snoc_last] using hg a'
        | cast b' =>
          simpa [Fin.snoc_castSucc] using prev.2 a' b' (Fin.castSucc_lt_castSucc_iff.mp hab)
  have hbuild_eq : ∀ k (r : Fin k), (build (k + 1)).1 r.castSucc = (build k).1 r := fun k r => by
    dsimp only [build]
    exact Fin.snoc_castSucc _ _ r
  let x : ℕ → G := fun k => (build (k + 1)).1 (Fin.last k)
  have hx_eq : ∀ {j k} (h : j < k), (build k).1 ⟨j, h⟩ = x j := by
    intro j k h
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hjk : j = k
      · subst hjk; rfl
      · have hlt : j < k := by omega
        have h1 : (⟨j, h⟩ : Fin (k + 1)) = (⟨j, hlt⟩ : Fin k).castSucc := rfl
        rw [h1, hbuild_eq k ⟨j, hlt⟩, ih hlt]
  have hx_avoid : ∀ {j k}, j < k → x k ∉ (fun y => x j * y) '' B := by
    intro j k hjk
    have := (build (k + 1)).2 ⟨j, Nat.lt_succ_of_lt hjk⟩ (Fin.last k) (by exact hjk)
    rwa [hx_eq (Nat.lt_succ_of_lt hjk)] at this
  have hdisj : Pairwise (fun j k =>
      Disjoint ((fun y => x j * y) '' L) ((fun y => x k * y) '' L)) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
    rw [Set.disjoint_left]
    rintro _ ⟨l1, hl1, rfl⟩ ⟨l2, hl2, heq⟩
    apply hx_avoid hlt
    refine ⟨l1 * l2⁻¹, ⟨(l1, l2), ⟨hl1, hl2⟩, rfl⟩, ?_⟩
    have : x j * l1 = x k * l2 := heq.symm
    calc x j * (l1 * l2⁻¹) = (x j * l1) * l2⁻¹ := (mul_assoc _ _ _).symm
      _ = (x k * l2) * l2⁻¹ := by rw [this]
      _ = x k := mul_inv_cancel_right _ _
  have htend : Tendsto x atTop (cocompact G) := by
    rw [Filter.hasBasis_cocompact.tendsto_right_iff]
    intro C hC
    -- Prove {k | x k ∈ C} is finite by Haar measure of C * L
    have hCL_comp : IsCompact ((fun p : G × G => p.1 * p.2) '' (C ×ˢ L)) :=
      (hC.prod hL_comp).image (continuous_fst.mul continuous_snd)
    have hCL_lt_top : μ ((fun p : G × G => p.1 * p.2) '' (C ×ˢ L)) < ⊤ :=
      hCL_comp.measure_lt_top
    have hU_pos : 0 < μ U := hU_open.measure_pos μ ⟨1, h1U⟩
    have hfin : {k : ℕ | x k ∈ C}.Finite := by
      by_contra hinf
      have hinf' : {k : ℕ | x k ∈ C}.Infinite := hinf
      -- Choose N large enough that N * μ U > μ (C * L)
      have hU_ne_zero : μ U ≠ 0 := hU_pos.ne'
      obtain ⟨N, hN⟩ := exists_nat_gt ((μ ((fun p : G × G => p.1 * p.2) '' (C ×ˢ L))).toReal /
        (μ U).toReal)
      have hU_lt_top : μ U < ⊤ := lt_of_le_of_lt (measure_mono hU_sub_L) hL_comp.measure_lt_top
      have hU_toReal_pos : 0 < (μ U).toReal := ENNReal.toReal_pos hU_ne_zero hU_lt_top.ne
      obtain ⟨F, hFsub, hFcard⟩ := hinf'.exists_subset_card_eq N
      have hsub_union : (⋃ k ∈ F, (fun y => x k * y) '' U) ⊆
          (fun p : G × G => p.1 * p.2) '' (C ×ˢ L) := by
        rintro _ ⟨_, ⟨k, rfl⟩, _, ⟨hk, rfl⟩, u, hu, rfl⟩
        exact ⟨(x k, u), ⟨hFsub hk, hU_sub_L hu⟩, rfl⟩
      have hmeas_U : ∀ k ∈ F, MeasurableSet ((fun y => x k * y) '' U) := fun k _ =>
        ((Homeomorph.mulLeft (x k)).isOpenMap U hU_open).measurableSet
      have hdisj_U : (F : Set ℕ).PairwiseDisjoint (fun k => (fun y => x k * y) '' U) := by
        intro j _ k _ hjk
        exact (hdisj hjk).mono (Set.image_mono hU_sub_L) (Set.image_mono hU_sub_L)
      have hsum_meas : μ (⋃ k ∈ F, (fun y => x k * y) '' U) =
          ∑ k ∈ F, μ ((fun y => x k * y) '' U) :=
        measure_biUnion_finset hdisj_U hmeas_U
      have hterm : ∀ k ∈ F, μ ((fun y => x k * y) '' U) = μ U := fun k _ => by
        rw [show (fun y => x k * y) '' U = (fun y => (x k)⁻¹ * y) ⁻¹' U by
          ext y; simp]
        exact (measurePreserving_mul_left μ (x k)⁻¹).measure_preimage
          hU_open.measurableSet.nullMeasurableSet
      have hbound_enn : (N : ENNReal) * μ U ≤ μ ((fun p : G × G => p.1 * p.2) '' (C ×ˢ L)) := by
        calc (N : ENNReal) * μ U = ∑ _k ∈ F, μ U := by simp [hFcard]
          _ = ∑ k ∈ F, μ ((fun y => x k * y) '' U) :=
            Finset.sum_congr rfl (fun k hk => (hterm k hk).symm)
          _ = μ (⋃ k ∈ F, (fun y => x k * y) '' U) := hsum_meas.symm
          _ ≤ μ ((fun p : G × G => p.1 * p.2) '' (C ×ˢ L)) := measure_mono hsub_union
      have hbound_real : (N : ℝ) * (μ U).toReal ≤
          (μ ((fun p : G × G => p.1 * p.2) '' (C ×ˢ L))).toReal := by
        have := ENNReal.toReal_mono hCL_lt_top.ne hbound_enn
        simpa [ENNReal.toReal_mul] using this
      have hlt_real : (μ ((fun p : G × G => p.1 * p.2) '' (C ×ˢ L))).toReal <
          (N : ℝ) * (μ U).toReal := (div_lt_iff₀ hU_toReal_pos).mp hN
      linarith
    rw [Filter.eventually_atTop]
    by_cases hne : {k : ℕ | x k ∈ C}.Nonempty
    · obtain ⟨M, hM⟩ := hfin.bddAbove
      exact ⟨M + 1, fun k hk hxk => by have := hM hxk; omega⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun k _ hxk => by have : k ∈ (∅ : Set ℕ) := hne ▸ hxk; exact this⟩
  exact ⟨L, U, x, hL_comp, Set.subset_union_left, hU_open, h1U, hU_sub_L, hU_symm, hdisj, htend⟩

lemma coeFn_leftTranslateLinf {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (x : G) (f : Lp ℂ ⊤ μ) :
    (leftTranslateLinf μ x f : G → ℂ) =ᵐ[μ] (fun y => f (x * y)) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ x)

lemma leftTranslateLinf_add {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (x : G) (f g : Lp ℂ ⊤ μ) :
    leftTranslateLinf μ x (f + g) = leftTranslateLinf μ x f + leftTranslateLinf μ x g := by
  apply Lp.ext
  have h1 := coeFn_leftTranslateLinf μ x (f + g)
  have h2 := Lp.coeFn_add (leftTranslateLinf μ x f) (leftTranslateLinf μ x g)
  have hf := coeFn_leftTranslateLinf μ x f
  have hg := coeFn_leftTranslateLinf μ x g
  have hfg := (measurePreserving_mul_left μ x).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f g)
  filter_upwards [h1, h2, hf, hg, hfg] with y hy1 hy2 hyf hyg hyfg
  rw [hy1, hy2, Pi.add_apply, hyf, hyg]
  exact hyfg

lemma leftTranslateLinf_smul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (x : G) (c : ℂ) (f : Lp ℂ ⊤ μ) :
    leftTranslateLinf μ x (c • f) = c • leftTranslateLinf μ x f := by
  apply Lp.ext
  have h1 := coeFn_leftTranslateLinf μ x (c • f)
  have h2 := Lp.coeFn_smul c (leftTranslateLinf μ x f)
  have h3 := coeFn_leftTranslateLinf μ x f
  have h4 := (measurePreserving_mul_left μ x).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)
  filter_upwards [h1, h2, h3, h4] with z hz1 hz2 hz3 hz4
  rw [hz1, hz2, Pi.smul_apply, hz3]
  exact hz4

lemma norm_leftTranslateLinf {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (x : G) (f : Lp ℂ ⊤ μ) :
    ‖leftTranslateLinf μ x f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_mul_left μ x)

lemma leftTranslateLinf_comp {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (x y : G) (f : Lp ℂ ⊤ μ) :
    leftTranslateLinf μ x (leftTranslateLinf μ y f) = leftTranslateLinf μ (y * x) f := by
  apply Lp.ext
  have h1 := coeFn_leftTranslateLinf μ x (leftTranslateLinf μ y f)
  have h2 := (measurePreserving_mul_left μ x).quasiMeasurePreserving.ae_eq_comp
    (coeFn_leftTranslateLinf μ y f)
  have h3 := coeFn_leftTranslateLinf μ (y * x) f
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  dsimp only [Function.comp] at hz2
  rw [hz1, hz2, hz3, mul_assoc]

lemma leftTranslateLinf_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (f : Lp ℂ ⊤ μ) :
    leftTranslateLinf μ 1 f = f := by
  apply Lp.ext
  filter_upwards [coeFn_leftTranslateLinf μ 1 f] with z hz
  simpa using hz

lemma part1c_compact_support {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (hnc : ¬ CompactSpace G)
    (n : StrongDual ℂ (Lp ℂ ⊤ μ)) (hn : HasC0Orbit μ n)
    (g : G → ℂ) (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (hmem : MemLp g ⊤ μ) : n (hmem.toLp g) = 0 := by
  classical
  let K : Set G := tsupport g
  have hK : IsCompact K := hg_supp
  have hg_zero : ∀ y, y ∉ K → g y = 0 := fun y hy => by
    have hns : y ∉ Function.support g := fun hs => hy (subset_tsupport g hs)
    exact Function.notMem_support.mp hns
  -- Uniform bound on g
  have hMg_ex : ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ y, ‖g y‖ ≤ Mg := by
    by_cases hne : K.Nonempty
    · obtain ⟨y0, -, hy0⟩ := hK.exists_isMaxOn hne hg_cont.norm.continuousOn
      refine ⟨‖g y0‖, norm_nonneg _, fun y => ?_⟩
      by_cases hy : y ∈ K
      · exact hy0 hy
      · rw [hg_zero y hy, norm_zero]; exact norm_nonneg _
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, le_rfl, fun y => ?_⟩
      have hy : y ∉ K := by rw [hne]; exact Set.notMem_empty y
      rw [hg_zero y hy, norm_zero]
  obtain ⟨Mg, hMg_nonneg, hMg_bound⟩ := hMg_ex
  obtain ⟨L, U, x, hL_comp, hKL, hU_open, h1U, hUL, -, hdisjL, htend⟩ :=
    exists_escaping_disjoint_translates μ hnc K hK
  have hdisjK : Pairwise (fun j k =>
      Disjoint ((fun y => x j * y) '' K) ((fun y => x k * y) '' K)) := fun j k hjk =>
    (hdisjL hjk).mono (Set.image_mono hKL) (Set.image_mono hKL)
  let F (S : Set ℕ) (y : G) : ℂ :=
    if h : ∃ k ∈ S, y ∈ (fun z => x k * z) '' K then
      g ((x (Classical.choose h))⁻¹ * y)
    else 0
  have hF_on : ∀ (S : Set ℕ) (k : ℕ) (y : G), k ∈ S → y ∈ (fun z => x k * z) '' K →
      F S y = g ((x k)⁻¹ * y) := by
    intro S k y hk hy
    have h : ∃ j ∈ S, y ∈ (fun z => x j * z) '' K := ⟨k, hk, hy⟩
    simp only [F, dif_pos h]
    have hspec := Classical.choose_spec h
    have heq : Classical.choose h = k := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisjK hne) hspec.2 hy
    rw [heq]
  have hF_bound : ∀ (S : Set ℕ) (y : G), ‖F S y‖ ≤ Mg := by
    intro S y
    by_cases h : ∃ k ∈ S, y ∈ (fun z => x k * z) '' K
    · simp only [F, dif_pos h]; exact hMg_bound _
    · simp only [F, dif_neg h, norm_zero]; exact hMg_nonneg
  have hF_cont : ∀ S : Set ℕ, Continuous (F S) := by
    intro S
    rw [continuous_iff_continuousAt]
    intro y0
    let W : Set G := (fun u => y0 * u) '' U
    have hW_open : IsOpen W := (Homeomorph.mulLeft y0).isOpenMap U hU_open
    have hy0W : y0 ∈ W := ⟨1, h1U, mul_one y0⟩
    have hW_nhds : W ∈ 𝓝 y0 := hW_open.mem_nhds hy0W
    let C : Set G := (fun p : G × G => y0 * p.1 * p.2⁻¹) '' (L ×ˢ K)
    have hC_comp : IsCompact C :=
      (hL_comp.prod hK).image ((continuous_const_mul y0 |>.comp continuous_fst).mul
        continuous_snd.inv)
    have hev : ∀ᶠ k in atTop, x k ∈ Cᶜ :=
      (Filter.hasBasis_cocompact.tendsto_right_iff.mp htend) C hC_comp
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let finS : Finset ℕ := (Finset.range N).filter (· ∈ S)
    let Gsum (y : G) : ℂ := ∑ k ∈ finS, g ((x k)⁻¹ * y)
    have hGsum_cont : Continuous Gsum :=
      continuous_finsetSum finS fun k _ => hg_cont.comp (continuous_const_mul (x k)⁻¹)
    have heq_on : ∀ y ∈ W, F S y = Gsum y := by
      intro y hyW
      obtain ⟨u, hu, rfl⟩ := hyW
      have hk_lt : ∀ k : ℕ, y0 * u ∈ (fun z => x k * z) '' K → k < N := by
        intro k ⟨z, hz, hxz⟩
        by_contra hge
        have hxkC : x k ∈ C := by
          refine ⟨(u, z), ⟨hUL hu, hz⟩, ?_⟩
          have : x k * z = y0 * u := hxz
          calc y0 * u * z⁻¹ = (x k * z) * z⁻¹ := by rw [← this]
            _ = x k := mul_inv_cancel_right _ _
        exact hN k (not_lt.mp hge) hxkC
      by_cases hex : ∃ k ∈ S, y0 * u ∈ (fun z => x k * z) '' K
      · obtain ⟨k, hkS, hky⟩ := hex
        have hkN : k < N := hk_lt k hky
        have hk_mem : k ∈ finS := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, hkS⟩
        rw [hF_on S k _ hkS hky]
        symm
        refine Finset.sum_eq_single k (fun j hj hjk => ?_) (fun hnot => absurd hk_mem hnot)
        have hnot_mem : y0 * u ∉ (fun z => x j * z) '' K :=
          fun hjy => Set.disjoint_left.mp (hdisjK hjk) hjy hky
        have hinv_not : (x j)⁻¹ * (y0 * u) ∉ K := fun hmem =>
          hnot_mem ⟨(x j)⁻¹ * (y0 * u), hmem, mul_inv_cancel_left _ _⟩
        exact hg_zero _ hinv_not
      · simp only [F, dif_neg hex]
        symm
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjS : j ∈ S := (Finset.mem_filter.mp hj).2
        have hnot_mem : y0 * u ∉ (fun z => x j * z) '' K := fun hjy => hex ⟨j, hjS, hjy⟩
        have hinv_not : (x j)⁻¹ * (y0 * u) ∉ K := fun hmem =>
          hnot_mem ⟨(x j)⁻¹ * (y0 * u), hmem, mul_inv_cancel_left _ _⟩
        exact hg_zero _ hinv_not
    have hev_eq : F S =ᶠ[𝓝 y0] Gsum := Filter.eventuallyEq_iff_exists_mem.mpr ⟨W, hW_nhds, heq_on⟩
    exact hGsum_cont.continuousAt.congr hev_eq.symm
  have hF_mem : ∀ S : Set ℕ, MemLp (F S) ⊤ μ := fun S =>
    memLp_top_of_bound (hF_cont S).aestronglyMeasurable Mg (Eventually.of_forall (hF_bound S))
  let fLp (S : Set ℕ) : Lp ℂ ⊤ μ := (hF_mem S).toLp (F S)
  have hfLp_norm : ∀ S : Set ℕ, ‖fLp S‖ ≤ Mg := fun S =>
    lp_norm_le_of_ae_bound (fLp S) hMg_nonneg (by
      filter_upwards [(hF_mem S).coeFn_toLp] with y hy
      rw [hy]; exact hF_bound S y)
  have hfLp_add : ∀ s t : Set ℕ, Disjoint s t → fLp (s ∪ t) = fLp s + fLp t := by
    intro s t hst
    apply Lp.ext
    have h1 := (hF_mem (s ∪ t)).coeFn_toLp
    have h2 := Lp.coeFn_add (fLp s) (fLp t)
    have hs := (hF_mem s).coeFn_toLp
    have ht := (hF_mem t).coeFn_toLp
    filter_upwards [h1, h2, hs, ht] with y hy1 hy2 hys hyt
    rw [hy1, hy2, Pi.add_apply, hys, hyt]
    by_cases h_in_s : ∃ k ∈ s, y ∈ (fun z => x k * z) '' K
    · obtain ⟨k, hks, hky⟩ := h_in_s
      have h_not_t : ¬ ∃ j ∈ t, y ∈ (fun z => x j * z) '' K := by
        rintro ⟨j, hjt, hjy⟩
        have hkj : k ≠ j := fun heq => Set.disjoint_left.mp hst hks (heq ▸ hjt)
        exact Set.disjoint_left.mp (hdisjK hkj) hky hjy
      rw [hF_on (s ∪ t) k y (Or.inl hks) hky, hF_on s k y hks hky]
      simp only [F, dif_neg h_not_t, add_zero]
    · by_cases h_in_t : ∃ k ∈ t, y ∈ (fun z => x k * z) '' K
      · obtain ⟨k, hkt, hky⟩ := h_in_t
        rw [hF_on (s ∪ t) k y (Or.inr hkt) hky, hF_on t k y hkt hky]
        simp only [F, dif_neg h_in_s, zero_add]
      · have h_not_st : ¬ ∃ k ∈ s ∪ t, y ∈ (fun z => x k * z) '' K := by
          rintro ⟨k, hks | hkt, hky⟩
          · exact h_in_s ⟨k, hks, hky⟩
          · exact h_in_t ⟨k, hkt, hky⟩
        simp only [F, dif_neg h_not_st, dif_neg h_in_s, dif_neg h_in_t, add_zero]
  have hfLp_single : ∀ m : ℕ, leftTranslateLinf μ (x m) (fLp {m}) = hmem.toLp g := by
    intro m
    apply Lp.ext
    have h1 := coeFn_leftTranslateLinf μ (x m) (fLp {m})
    have h2 := (measurePreserving_mul_left μ (x m)).quasiMeasurePreserving.ae_eq_comp
      (hF_mem {m}).coeFn_toLp
    have h3 := hmem.coeFn_toLp
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    dsimp only [Function.comp] at hy2
    rw [hy1, hy3, show (fLp {m} : G → ℂ) (x m * y) = F {m} (x m * y) from hy2]
    by_cases hyK : y ∈ K
    · rw [hF_on {m} m (x m * y) (Set.mem_singleton m) ⟨y, hyK, rfl⟩, inv_mul_cancel_left]
    · have hnot : ¬ ∃ k ∈ ({m} : Set ℕ), x m * y ∈ (fun z => x k * z) '' K := by
        rintro ⟨k, rfl, z, hzK, hxz⟩
        exact hyK (mul_left_cancel hxz ▸ hzK)
      simp only [F, dif_neg hnot]
      exact (hg_zero y hyK).symm
  let ν : ℕ → Set ℕ → ℂ := fun m S => psi μ n (fLp S) (x m)
  refine phillips_diagonal_zero ν (‖n‖ * Mg) (mul_nonneg (norm_nonneg _) hMg_nonneg) ?_ ?_ ?_
    (n (hmem.toLp g)) ?_
  · intro m s t hst
    simp only [ν, psi, hfLp_add s t hst, leftTranslateLinf_add, map_add]
  · intro m S
    calc ‖ν m S‖ = ‖n (leftTranslateLinf μ (x m) (fLp S))‖ := rfl
      _ ≤ ‖n‖ * ‖leftTranslateLinf μ (x m) (fLp S)‖ := n.le_opNorm _
      _ = ‖n‖ * ‖fLp S‖ := by
        rw [leftTranslateLinf, Lp.norm_compMeasurePreserving]
      _ ≤ ‖n‖ * Mg := mul_le_mul_of_nonneg_left (hfLp_norm S) (norm_nonneg _)
  · intro S
    exact (hn (fLp S)).2.comp htend
  · intro m
    simp only [ν, psi, hfLp_single m]

lemma part1c_c0_perp {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (hnc : ¬ CompactSpace G)
    (n : StrongDual ℂ (Lp ℂ ⊤ μ)) (hn : HasC0Orbit μ n)
    (g : ZeroAtInftyContinuousMap G ℂ) : n (c0ToLinf μ g) = 0 := by
  classical
  apply norm_eq_zero.mp
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  set δ : ℝ := ε / (‖n‖ + 1)
  have hδ : 0 < δ := div_pos hε (by linarith [norm_nonneg n])
  have hev : ∀ᶠ y in cocompact G, ‖g y‖ < δ :=
    g.zero_at_infty'.norm.eventually (gt_mem_nhds (by simpa using hδ))
  obtain ⟨K0, hK0_comp, hK0_out⟩ := Filter.hasBasis_cocompact.eventually_iff.mp hev
  -- Cover K0 by finitely many compact neighborhoods to get open V ⊆ compact L
  have hcov_ex : ∀ y : G, ∃ (C V : Set G), IsCompact C ∧ IsOpen V ∧ y ∈ V ∧ V ⊆ C := fun y => by
    obtain ⟨C, hC, hCnhds⟩ := exists_compact_mem_nhds y
    obtain ⟨V, hVC, hVopen, hyV⟩ := mem_nhds_iff.mp hCnhds
    exact ⟨C, V, hC, hVopen, hyV, hVC⟩
  choose C V hC_comp hV_open hyV hVC using hcov_ex
  have hK0_cov : K0 ⊆ ⋃ y ∈ K0, V y := fun y hy => Set.mem_biUnion hy (hyV y)
  obtain ⟨F, -, hFfin, hFcov⟩ :=
    hK0_comp.elim_finite_subcover_image (fun y _ => hV_open y) hK0_cov
  let Vtot : Set G := ⋃ y ∈ F, V y
  let Ltot : Set G := ⋃ y ∈ F, C y
  have hVtot_open : IsOpen Vtot := isOpen_biUnion fun y _ => hV_open y
  have hLtot_comp : IsCompact Ltot := hFfin.isCompact_biUnion fun y _ => hC_comp y
  have hV_sub_L : Vtot ⊆ Ltot := Set.iUnion₂_mono fun y _ => hVC y
  have hdisj : Disjoint K0 Vtotᶜ := Set.disjoint_compl_right_iff_subset.mpr hFcov
  obtain ⟨χ, hχ0, hχ1, hχ01⟩ :=
    exists_continuous_zero_one_of_isCompact hK0_comp hVtot_open.isClosed_compl hdisj
  let g1 : G → ℂ := fun y => ((1 - χ y : ℝ) : ℂ) * g y
  have hg1_cont : Continuous g1 :=
    (Complex.continuous_ofReal.comp (continuous_const.sub χ.continuous)).mul g.continuous
  have hg1_supp : HasCompactSupport g1 := by
    refine HasCompactSupport.of_support_subset_isCompact hLtot_comp ?_
    intro y hy
    have hyV : y ∈ Vtot := by
      by_contra hnot
      have h1 : χ y = 1 := hχ1 hnot
      have : g1 y = 0 := by simp [g1, h1]
      exact hy this
    exact hV_sub_L hyV
  have hg1_mem : MemLp g1 ⊤ μ := by
    refine memLp_top_of_bound hg1_cont.aestronglyMeasurable ‖g.toBCF‖
      (Eventually.of_forall fun y => ?_)
    have h01 := hχ01 y
    have h1χ : ‖((1 - χ y : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [h01.2])]
      linarith [h01.1]
    calc ‖g1 y‖ = ‖((1 - χ y : ℝ) : ℂ)‖ * ‖g y‖ := norm_mul _ _
      _ ≤ 1 * ‖g.toBCF‖ := mul_le_mul h1χ (g.toBCF.norm_coe_le_norm y) (norm_nonneg _) zero_le_one
      _ = ‖g.toBCF‖ := one_mul _
  have hn_g1 : n (hg1_mem.toLp g1) = 0 :=
    part1c_compact_support μ hnc n hn g1 hg1_cont hg1_supp hg1_mem
  have hdiff_bound : ‖c0ToLinf μ g - hg1_mem.toLp g1‖ ≤ δ := by
    refine lp_norm_le_of_ae_bound _ hδ.le ?_
    have hsub := Lp.coeFn_sub (c0ToLinf μ g) (hg1_mem.toLp g1)
    have hg0 : (c0ToLinf μ g : G → ℂ) =ᵐ[μ] g.toBCF :=
      (BoundedContinuousFunction.memLp_top (μ := μ) g.toBCF).coeFn_toLp
    have hg1c := hg1_mem.coeFn_toLp
    filter_upwards [hsub, hg0, hg1c] with y hsy hgy hg1y
    rw [hsy, Pi.sub_apply, hgy, hg1y]
    have heq : (g.toBCF y : ℂ) - g1 y = ((χ y : ℝ) : ℂ) * g y := by
      simp only [g1, ZeroAtInftyContinuousMap.toBCF_apply, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ01 y).1]
    by_cases hyK : y ∈ K0
    · have h0 : χ y = 0 := hχ0 hyK
      rw [h0, zero_mul]; exact hδ.le
    · have hlt : ‖g y‖ < δ := hK0_out hyK
      calc χ y * ‖g y‖ ≤ 1 * ‖g y‖ := mul_le_mul_of_nonneg_right (hχ01 y).2 (norm_nonneg _)
        _ = ‖g y‖ := one_mul _
        _ ≤ δ := hlt.le
  calc ‖n (c0ToLinf μ g)‖ = ‖n (c0ToLinf μ g - hg1_mem.toLp g1)‖ := by
        rw [map_sub, hn_g1, sub_zero]
    _ ≤ ‖n‖ * ‖c0ToLinf μ g - hg1_mem.toLp g1‖ := n.le_opNorm _
    _ ≤ ‖n‖ * δ := mul_le_mul_of_nonneg_left hdiff_bound (norm_nonneg _)
    _ ≤ (‖n‖ + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    _ = ε := mul_div_cancel₀ ε (by linarith [norm_nonneg n])

/-! #### Part 1d: Regular Haar measure + `IsL1Functional` implies `n = 0` -/

lemma part1d_l1_zero {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (hreg : μ.Regular) (hnc : ¬ CompactSpace G)
    (n : StrongDual ℂ (Lp ℂ ⊤ μ)) (hn : HasC0Orbit μ n)
    (hl1 : IsL1Functional μ n) : n = 0 := by
  classical
  have : μ.Regular := hreg
  obtain ⟨φ, hφ⟩ := hl1
  by_contra hn0
  have hφ0 : φ ≠ 0 := by
    intro hzero
    apply hn0
    ext f
    simp only [hφ f, zero_apply]
    have hae : (fun y => f y * φ y) =ᵐ[μ] (fun _ => (0 : ℂ)) := by
      filter_upwards [hzero ▸ Lp.coeFn_zero ℂ 1 μ] with y hy
      simp [hy]
    rw [integral_congr_ae hae, integral_zero]
  have hnorm_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ0
  let φm : G → ℂ := (Lp.aestronglyMeasurable φ).mk (φ : G → ℂ)
  have hφm_meas : Measurable φm := (Lp.aestronglyMeasurable φ).stronglyMeasurable_mk.measurable
  have hφm_ae : (φ : G → ℂ) =ᵐ[μ] φm := (Lp.aestronglyMeasurable φ).ae_eq_mk
  have hφm_int : Integrable φm μ := (L1.integrable_coeFn φ).congr hφm_ae
  have hnorm_eq : ∫ y, ‖φm y‖ ∂μ = ‖φ‖ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [hφm_ae] with y hy; rw [hy]
  let A (k : ℕ) : Set G := {y | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖φm y‖ ∧ ‖φm y‖ ≤ (k : ℝ) + 1}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
    (measurableSet_le measurable_const hφm_meas.norm).inter
      (measurableSet_le hφm_meas.norm measurable_const)
  have hA_fin : ∀ k, μ (A k) ≠ ⊤ := by
    intro k
    have hlt : ∫⁻ y, ‖φm y‖ₑ ∂μ < ⊤ := hφm_int.2
    have hpos : (0 : ENNReal) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hle : ENNReal.ofReal (1 / ((k : ℝ) + 1)) * μ (A k) ≤ ∫⁻ y, ‖φm y‖ₑ ∂μ := by
      calc ENNReal.ofReal (1 / ((k : ℝ) + 1)) * μ (A k)
          = ∫⁻ _y in A k, ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∂μ := by simp
        _ ≤ ∫⁻ y in A k, ‖φm y‖ₑ ∂μ := by
          refine setLIntegral_mono' (hA_meas k) fun y hy => ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hy.1
        _ ≤ ∫⁻ y, ‖φm y‖ₑ ∂μ := setLIntegral_le_lintegral _ _
    intro htop
    rw [htop, ENNReal.mul_top hpos.ne'] at hle
    exact not_lt_of_ge hle hlt
  have htend_A : Tendsto (fun k => ∫ y, (A k).indicator (fun z => ‖φm z‖) y ∂μ)
      atTop (𝓝 (∫ y, ‖φm y‖ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖φm y‖) ?_ hφm_int.norm ?_ ?_
    · exact fun k => hφm_meas.norm.aestronglyMeasurable.indicator (hA_meas k)
    · intro k
      refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ A k
      · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (norm_nonneg _)]
      · simp [Set.indicator_of_notMem hy, norm_nonneg]
    · refine Eventually.of_forall fun y => ?_
      by_cases h0 : φm y = 0
      · have hconst0 : (fun n => (A n).indicator (fun z => ‖φm z‖) y) = fun _ => 0 := by
          ext n; by_cases hy : y ∈ A n <;> simp [Set.indicator, hy, h0]
        rw [hconst0, h0, norm_zero]
        exact tendsto_const_nhds
      · have hp : 0 < ‖φm y‖ := norm_pos_iff.mpr h0
        obtain ⟨k1, hk1⟩ := exists_nat_gt (1 / ‖φm y‖)
        obtain ⟨k2, hk2⟩ := exists_nat_gt ‖φm y‖
        refine tendsto_atTop_of_eventually_const (i₀ := max k1 k2) fun k hk => ?_
        have hk1' : (k1 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hk)
        have hk2' : (k2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hk)
        have hyA : y ∈ A k := by
          refine ⟨?_, by linarith⟩
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          have h1 : 1 / ‖φm y‖ < (k : ℝ) + 1 := by linarith
          have := (div_lt_iff₀ hp).mp h1
          linarith
        simp [Set.indicator_of_mem hyA]
  rw [hnorm_eq] at htend_A
  have hevA : ∀ᶠ k in atTop, (7 / 8 : ℝ) * ‖φ‖ < ∫ y, (A k).indicator (fun z => ‖φm z‖) y ∂μ :=
    htend_A.eventually (lt_mem_nhds (by linarith))
  obtain ⟨k, hk_int⟩ := hevA.exists
  have hAk_int : (7 / 8 : ℝ) * ‖φ‖ < ∫ y in A k, ‖φm y‖ ∂μ := by
    rwa [integral_indicator (hA_meas k)] at hk_int
  have hε_ne : ENNReal.ofReal (‖φ‖ / (8 * ((k : ℝ) + 1))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨K, hKA, hK_comp, hK_sdiff⟩ :=
    (hA_meas k).exists_isCompact_sdiff_lt (hA_fin k) hε_ne
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hKc_bound : ∫ y in Kᶜ, ‖φm y‖ ∂μ < (1 / 4 : ℝ) * ‖φ‖ := by
    have hsplit_set : Kᶜ = (A k)ᶜ ∪ (A k \ K) := by
      ext y
      by_cases hy : y ∈ A k
      · simp [hy]
      · have hyK : y ∉ K := fun h => hy (hKA h)
        simp [hy, hyK]
    have hdisj_set : Disjoint (A k)ᶜ (A k \ K) := by
      rw [Set.disjoint_left]; intro y hy1 hy2; exact hy1 hy2.1
    rw [hsplit_set, setIntegral_union hdisj_set ((hA_meas k).diff hK_meas)
      hφm_int.norm.integrableOn hφm_int.norm.integrableOn]
    have h1 : ∫ y in (A k)ᶜ, ‖φm y‖ ∂μ < (1 / 8 : ℝ) * ‖φ‖ := by
      have htot := integral_add_compl (hA_meas k) hφm_int.norm
      rw [hnorm_eq] at htot
      linarith
    have h2 : ∫ y in A k \ K, ‖φm y‖ ∂μ < (1 / 8 : ℝ) * ‖φ‖ := by
      have hle_int : ∫ y in A k \ K, ‖φm y‖ ∂μ ≤ ∫ _y in A k \ K, ((k : ℝ) + 1) ∂μ := by
        refine setIntegral_mono_on hφm_int.norm.integrableOn ?_ ((hA_meas k).diff hK_meas) ?_
        · exact integrableOn_const (hs := (lt_of_le_of_lt (measure_mono Set.sdiff_subset)
            (lt_top_iff_ne_top.mpr (hA_fin k))).ne)
        · intro y hy; exact hy.1.2
      have hconst : ∫ _y in A k \ K, ((k : ℝ) + 1) ∂μ = (μ (A k \ K)).toReal * ((k : ℝ) + 1) := by
        simp [Measure.real]
      have hmu_lt : (μ (A k \ K)).toReal < ‖φ‖ / (8 * ((k : ℝ) + 1)) := by
        have hlt_real := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hK_sdiff
        rwa [ENNReal.toReal_ofReal (by positivity)] at hlt_real
      have hmul : (μ (A k \ K)).toReal * ((k : ℝ) + 1) < (1 / 8 : ℝ) * ‖φ‖ := by
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        calc (μ (A k \ K)).toReal * ((k : ℝ) + 1)
            < (‖φ‖ / (8 * ((k : ℝ) + 1))) * ((k : ℝ) + 1) :=
              mul_lt_mul_of_pos_right hmu_lt hkpos
          _ = (1 / 8 : ℝ) * ‖φ‖ := by field_simp
      linarith
    linarith
  have hK_lower : (3 / 4 : ℝ) * ‖φ‖ < ∫ y in K, ‖φm y‖ ∂μ := by
    have htot := integral_add_compl hK_meas hφm_int.norm
    rw [hnorm_eq] at htot
    linarith
  obtain ⟨L, -, x, -, hKL, -, -, -, -, hdisjL, htend⟩ :=
    exists_escaping_disjoint_translates μ hnc K hK_comp
  have hdisjK : Pairwise (fun j m =>
      Disjoint ((fun y => x j * y) '' K) ((fun y => x m * y) '' K)) := fun j m hjm =>
    (hdisjL hjm).mono (Set.image_mono hKL) (Set.image_mono hKL)
  let sgn (y : G) : ℂ := if φm y = 0 then 0 else star (φm y) / ((‖φm y‖ : ℝ) : ℂ)
  have hsgn_meas : Measurable sgn := by
    refine Measurable.ite (hφm_meas (measurableSet_singleton 0)) measurable_const ?_
    exact (Complex.continuous_conj.measurable.comp hφm_meas).div
      (Complex.continuous_ofReal.measurable.comp hφm_meas.norm)
  have hsgn_norm : ∀ y, ‖sgn y‖ ≤ 1 := by
    intro y
    by_cases h0 : φm y = 0
    · simp only [sgn, if_pos h0, norm_zero, zero_le_one]
    · simp only [sgn, if_neg h0, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
      rw [Complex.star_def, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr h0)]
  have hsgn_mul : ∀ y, sgn y * φm y = ((‖φm y‖ : ℝ) : ℂ) := by
    intro y
    by_cases h0 : φm y = 0
    · simp [sgn, h0]
    · simp only [sgn, if_neg h0]
      have hne : ((‖φm y‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', div_eq_iff hne]
      ring
  let F (z : G) : ℂ :=
    if h : ∃ j : ℕ, z ∈ (fun y => x j * y) '' K then
      sgn ((x (Classical.choose h))⁻¹ * z)
    else 0
  have hF_on : ∀ (j : ℕ) (z : G), z ∈ (fun y => x j * y) '' K → F z = sgn ((x j)⁻¹ * z) := by
    intro j z hz
    have h : ∃ m : ℕ, z ∈ (fun y => x m * y) '' K := ⟨j, hz⟩
    simp only [F, dif_pos h]
    have heq : Classical.choose h = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisjK hne) (Classical.choose_spec h) hz
    rw [heq]
  have hF_norm : ∀ z, ‖F z‖ ≤ 1 := by
    intro z
    by_cases h : ∃ j : ℕ, z ∈ (fun y => x j * y) '' K
    · simp only [F, dif_pos h]; exact hsgn_norm _
    · simp only [F, dif_neg h, norm_zero, zero_le_one]
  let FN (N : ℕ) (z : G) : ℂ :=
    ∑ j ∈ Finset.range N, ((fun y => x j * y) '' K).indicator (fun w => sgn ((x j)⁻¹ * w)) z
  have hFN_meas : ∀ N, Measurable (FN N) := fun N =>
    Finset.measurable_sum (Finset.range N) fun j _ =>
      (hsgn_meas.comp (measurable_const_mul (x j)⁻¹)).indicator
        ((hK_comp.image (continuous_const_mul (x j))).isClosed.measurableSet)
  have hFN_tend : ∀ z, Tendsto (fun N => FN N z) atTop (𝓝 (F z)) := by
    intro z
    by_cases h : ∃ j : ℕ, z ∈ (fun y => x j * y) '' K
    · obtain ⟨j, hjz⟩ := h
      refine tendsto_atTop_of_eventually_const (i₀ := j + 1) fun N hN => ?_
      rw [hF_on j z hjz]
      simp only [FN]
      rw [Finset.sum_eq_single j]
      · exact Set.indicator_of_mem hjz _
      · intro m _ hmj
        exact Set.indicator_of_notMem (fun hmz => Set.disjoint_left.mp (hdisjK hmj) hmz hjz) _
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_of_succ_le hN)) hnot
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => ?_
      simp only [F, dif_neg h, FN]
      exact Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (fun hjz => h ⟨j, hjz⟩) _
  have hF_meas : Measurable F :=
    measurable_of_tendsto_metrizable hFN_meas (tendsto_pi_nhds.mpr hFN_tend)
  have hF_mem : MemLp F ⊤ μ :=
    memLp_top_of_bound hF_meas.aestronglyMeasurable 1 (Eventually.of_forall hF_norm)
  let fLp : Lp ℂ ⊤ μ := hF_mem.toLp F
  have hpsi_lower : ∀ j : ℕ, (1 / 2 : ℝ) * ‖φ‖ < ‖psi μ n fLp (x j)‖ := by
    intro j
    have heq : psi μ n fLp (x j) = ∫ y, F (x j * y) * φm y ∂μ := by
      rw [psi, hφ]
      refine integral_congr_ae ?_
      have h1 := coeFn_leftTranslateLinf μ (x j) fLp
      have h2 := (measurePreserving_mul_left μ (x j)).quasiMeasurePreserving.ae_eq_comp
        hF_mem.coeFn_toLp
      filter_upwards [h1, h2, hφm_ae] with y hy1 hy2 hyφ
      dsimp only [Function.comp] at hy2
      rw [hy1, hyφ, show (fLp : G → ℂ) (x j * y) = F (x j * y) from hy2]
    have hint_j : Integrable (fun y => F (x j * y) * φm y) μ := by
      refine hφm_int.norm.mono'
        (((hF_meas.comp (measurable_const_mul (x j))).mul hφm_meas).aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul]
      calc ‖F (x j * y)‖ * ‖φm y‖ ≤ 1 * ‖φm y‖ :=
            mul_le_mul_of_nonneg_right (hF_norm _) (norm_nonneg _)
        _ = ‖φm y‖ := one_mul _
    rw [heq, ← integral_add_compl hK_meas hint_j]
    have hK_eq : ∫ y in K, F (x j * y) * φm y ∂μ = ((∫ y in K, ‖φm y‖ ∂μ : ℝ) : ℂ) := by
      have hofR : ((∫ y in K, ‖φm y‖ ∂μ : ℝ) : ℂ) = ∫ y in K, ((‖φm y‖ : ℝ) : ℂ) ∂μ :=
        (Complex.ofRealCLM.integral_comp_comm hφm_int.norm.integrableOn).symm
      rw [hofR]
      refine setIntegral_congr_fun hK_meas fun y hy => ?_
      rw [hF_on j (x j * y) ⟨y, hy, rfl⟩, inv_mul_cancel_left, hsgn_mul y]
    have hKc_le : ‖∫ y in Kᶜ, F (x j * y) * φm y ∂μ‖ ≤ ∫ y in Kᶜ, ‖φm y‖ ∂μ := by
      calc ‖∫ y in Kᶜ, F (x j * y) * φm y ∂μ‖
          ≤ ∫ y in Kᶜ, ‖F (x j * y) * φm y‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in Kᶜ, ‖φm y‖ ∂μ := by
          refine setIntegral_mono_on hint_j.norm.integrableOn hφm_int.norm.integrableOn
            hK_meas.compl fun y _ => ?_
          rw [norm_mul]
          calc ‖F (x j * y)‖ * ‖φm y‖ ≤ 1 * ‖φm y‖ :=
                mul_le_mul_of_nonneg_right (hF_norm _) (norm_nonneg _)
            _ = ‖φm y‖ := one_mul _
    have htri : ‖∫ y in K, F (x j * y) * φm y ∂μ‖ ≤
        ‖(∫ y in K, F (x j * y) * φm y ∂μ) + ∫ y in Kᶜ, F (x j * y) * φm y ∂μ‖ +
        ‖∫ y in Kᶜ, F (x j * y) * φm y ∂μ‖ := by
      have := norm_sub_le ((∫ y in K, F (x j * y) * φm y ∂μ) +
        ∫ y in Kᶜ, F (x j * y) * φm y ∂μ) (∫ y in Kᶜ, F (x j * y) * φm y ∂μ)
      simpa using this
    have hnorm_K : ‖∫ y in K, F (x j * y) * φm y ∂μ‖ = ∫ y in K, ‖φm y‖ ∂μ := by
      rw [hK_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (setIntegral_nonneg hK_meas fun y _ => norm_nonneg _)]
    linarith [htri, hnorm_K, hK_lower, hKc_le, hKc_bound]
  have ht0 : Tendsto (fun j => ‖psi μ n fLp (x j)‖) atTop (𝓝 (0 : ℝ)) := by
    rw [show (0 : ℝ) = ‖(0 : ℂ)‖ from by simp]
    exact (hn fLp).2.norm.comp htend
  have hev0 : ∀ᶠ j in atTop, ‖psi μ n fLp (x j)‖ < (1 / 2 : ℝ) * ‖φ‖ :=
    ht0.eventually (gt_mem_nhds (by linarith))
  obtain ⟨j, hj⟩ := hev0.exists
  linarith [hpsi_lower j]

/-! ### Section C: Ultrafilter limit helper -/

open scoped Classical in
noncomputable def uLim {ι : Type*} (𝒰 : Ultrafilter ι) (a : ι → ℂ) : ℂ :=
  if h : ∃ z : ℂ, Tendsto a (𝒰 : Filter ι) (𝓝 z) then Classical.choose h else 0

lemma uLim_spec {ι : Type*} (𝒰 : Ultrafilter ι) {a : ι → ℂ}
    (hb : ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C) : Tendsto a (𝒰 : Filter ι) (𝓝 (uLim 𝒰 a)) := by
  obtain ⟨C, hC⟩ := hb
  set C' : ℝ := max C 0
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) C') := isCompact_closedBall 0 C'
  have hle : ((𝒰.map a : Ultrafilter ℂ) : Filter ℂ) ≤ 𝓟 (Metric.closedBall (0 : ℂ) C') := by
    rw [Filter.le_principal_iff]
    change a ⁻¹' Metric.closedBall (0 : ℂ) C' ∈ (𝒰 : Filter ι)
    refine Filter.mem_of_superset Filter.univ_mem fun i _ => ?_
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact (hC i).trans (le_max_left _ _)
  obtain ⟨z, -, hz⟩ := hcomp.ultrafilter_le_nhds (𝒰.map a) hle
  have hex : ∃ w : ℂ, Tendsto a (𝒰 : Filter ι) (𝓝 w) := ⟨z, hz⟩
  simpa only [uLim, dif_pos hex] using Classical.choose_spec hex

lemma uLim_eq_of_tendsto {ι : Type*} (𝒰 : Ultrafilter ι) {a : ι → ℂ} {z : ℂ}
    (h : Tendsto a (𝒰 : Filter ι) (𝓝 z)) : uLim 𝒰 a = z := by
  have hex : ∃ w : ℂ, Tendsto a (𝒰 : Filter ι) (𝓝 w) := ⟨z, h⟩
  simp only [uLim, dif_pos hex]
  exact tendsto_nhds_unique (Classical.choose_spec hex) h

lemma uLim_add {ι : Type*} (𝒰 : Ultrafilter ι) {a b : ι → ℂ}
    (ha : ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C) (hb : ∃ C : ℝ, ∀ i, ‖b i‖ ≤ C) :
    uLim 𝒰 (fun i => a i + b i) = uLim 𝒰 a + uLim 𝒰 b :=
  uLim_eq_of_tendsto 𝒰 ((uLim_spec 𝒰 ha).add (uLim_spec 𝒰 hb))

lemma uLim_smul {ι : Type*} (𝒰 : Ultrafilter ι) (c : ℂ) {a : ι → ℂ}
    (ha : ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C) :
    uLim 𝒰 (fun i => c * a i) = c * uLim 𝒰 a :=
  uLim_eq_of_tendsto 𝒰 ((tendsto_const_nhds (x := c)).mul (uLim_spec 𝒰 ha))

lemma uLim_const {ι : Type*} (𝒰 : Ultrafilter ι) (c : ℂ) :
    uLim 𝒰 (fun _ => c) = c :=
  uLim_eq_of_tendsto 𝒰 tendsto_const_nhds

lemma norm_uLim_le {ι : Type*} (𝒰 : Ultrafilter ι) {a : ι → ℂ} {C : ℝ}
    (hC : ∀ i, ‖a i‖ ≤ C) : ‖uLim 𝒰 a‖ ≤ C :=
  le_of_tendsto (uLim_spec 𝒰 ⟨C, hC⟩).norm (Eventually.of_forall hC)

lemma uLim_congr {ι : Type*} (𝒰 : Ultrafilter ι) {a b : ι → ℂ}
    (ha : ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C) (hab : ∀ᶠ i in (𝒰 : Filter ι), a i = b i) :
    uLim 𝒰 a = uLim 𝒰 b :=
  (uLim_eq_of_tendsto 𝒰 ((uLim_spec 𝒰 ha).congr' hab)).symm

lemma uLim_conj {ι : Type*} (𝒰 : Ultrafilter ι) {a : ι → ℂ}
    (ha : ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C) :
    uLim 𝒰 (fun i => star (a i)) = star (uLim 𝒰 a) :=
  uLim_eq_of_tendsto 𝒰 (Complex.continuous_conj.continuousAt.tendsto.comp (uLim_spec 𝒰 ha))

lemma uLim_nonneg {ι : Type*} (𝒰 : Ultrafilter ι) {a : ι → ℂ}
    (ha : ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C)
    (hpos : ∀ i, 0 ≤ (a i).re ∧ (a i).im = 0) :
    0 ≤ (uLim 𝒰 a).re ∧ (uLim 𝒰 a).im = 0 := by
  have hspec := uLim_spec 𝒰 ha
  have hre : Tendsto (fun i => (a i).re) (𝒰 : Filter ι) (𝓝 (uLim 𝒰 a).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hspec
  have him : Tendsto (fun i => (a i).im) (𝒰 : Filter ι) (𝓝 (uLim 𝒰 a).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp hspec
  refine ⟨ge_of_tendsto hre (Eventually.of_forall fun i => (hpos i).1), ?_⟩
  exact tendsto_nhds_unique him (tendsto_const_nhds.congr fun i => ((hpos i).2).symm)

/-! ### Section D: Compact group characterization (Part 2) -/

lemma part2a_compact_l1 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (hreg : μ.Regular) (φ : Lp ℂ 1 μ) :
    ∃ n : StrongDual ℂ (Lp ℂ ⊤ μ),
      (∀ f : Lp ℂ ⊤ μ, n f = ∫ y, (f y) * (φ y) ∂μ) ∧ HasC0Orbit μ n := by
  have : μ.Regular := hreg
  have hint : ∀ f : Lp ℂ ⊤ μ, Integrable (fun y => f y * φ y) μ := fun f => by
    refine ((L1.integrable_coeFn φ).norm.const_mul ‖f‖).mono'
      ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable φ)) ?_
    filter_upwards [ae_norm_le_lp_norm f] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  let L : Lp ℂ ⊤ μ →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ y, f y * φ y ∂μ
      map_add' := fun f g => by
        have h1 : (fun y => (f + g : Lp ℂ ⊤ μ) y * φ y) =ᵐ[μ]
            (fun y => f y * φ y + g y * φ y) := by
          filter_upwards [Lp.coeFn_add f g] with y hy
          rw [hy, Pi.add_apply, add_mul]
        rw [integral_congr_ae h1, integral_add (hint f) (hint g)]
      map_smul' := fun c f => by
        have h1 : (fun y => (c • f : Lp ℂ ⊤ μ) y * φ y) =ᵐ[μ] (fun y => c * (f y * φ y)) := by
          filter_upwards [Lp.coeFn_smul c f] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul, mul_assoc]
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [integral_congr_ae h1, integral_const_mul] }
  have hL_bound : ∀ f : Lp ℂ ⊤ μ, ‖L f‖ ≤ ‖φ‖ * ‖f‖ := fun f => by
    calc ‖L f‖ = ‖∫ y, f y * φ y ∂μ‖ := rfl
      _ ≤ ∫ y, ‖f y * φ y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, ‖f‖ * ‖φ y‖ ∂μ := by
        refine integral_mono_ae (hint f).norm ((L1.integrable_coeFn φ).norm.const_mul ‖f‖) ?_
        filter_upwards [ae_norm_le_lp_norm f] with y hy
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
      _ = ‖f‖ * ∫ y, ‖φ y‖ ∂μ := integral_const_mul _ _
      _ = ‖φ‖ * ‖f‖ := by rw [← L1.norm_eq_integral_norm, mul_comm]
  let n : StrongDual ℂ (Lp ℂ ⊤ μ) := L.mkContinuous ‖φ‖ hL_bound
  refine ⟨n, fun f => rfl, fun f => ⟨?_, ?_⟩⟩
  · -- Continuity of psi μ n f
    by_cases hf0 : ‖f‖ = 0
    · have hfeq : f = 0 := norm_eq_zero.mp hf0
      have : psi μ n f = fun _ => 0 := by
        ext x; simp [psi, hfeq, leftTranslateLinf]
      rw [this]; exact continuous_const
    have hfpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0)
    have hpsi_eq : ∀ x : G, psi μ n f x = ∫ y, f y * φ (x⁻¹ * y) ∂μ := fun x => by
      have h1 : psi μ n f x = ∫ y, f (x * y) * φ y ∂μ := by
        change ∫ y, (leftTranslateLinf μ x f) y * φ y ∂μ = _
        refine integral_congr_ae ?_
        filter_upwards [coeFn_leftTranslateLinf μ x f] with y hy
        rw [hy]
      rw [h1, ← integral_mul_left_eq_self (fun y => f (x * y) * φ y) x⁻¹]
      simp [mul_inv_cancel_left]
    have htrans_int : ∀ x : G, Integrable (fun y => f y * φ (x⁻¹ * y)) μ := fun x => by
      have hmeas : AEStronglyMeasurable (fun y => φ (x⁻¹ * y)) μ :=
        (Lp.aestronglyMeasurable φ).comp_measurePreserving (measurePreserving_mul_left μ x⁻¹)
      have hint_φ : Integrable (fun y => ‖φ (x⁻¹ * y)‖) μ :=
        (measurePreserving_mul_left μ x⁻¹).integrable_comp_of_integrable
          (L1.integrable_coeFn φ).norm
      refine (hint_φ.const_mul ‖f‖).mono' ((Lp.aestronglyMeasurable f).mul hmeas) ?_
      filter_upwards [ae_norm_le_lp_norm f] with y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
    rw [continuous_iff_continuousAt]
    intro x0
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hδ_ne : ENNReal.ofReal (ε / (4 * ‖f‖)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    obtain ⟨g, -, hg_close, hg_cont, hg_mem⟩ :=
      (Lp.memLp φ).exists_hasCompactSupport_eLpNorm_sub_le (p := 1) ENNReal.one_ne_top hδ_ne
    have hg_int : Integrable g μ := (memLp_one_iff_integrable.mp hg_mem)
    have hsub_int : Integrable (fun y => ‖(φ : G → ℂ) y - g y‖) μ :=
      ((L1.integrable_coeFn φ).sub hg_int).norm
    have hsub_bound : ∫ y, ‖(φ : G → ℂ) y - g y‖ ∂μ ≤ ε / (4 * ‖f‖) := by
      have h1 : ENNReal.ofReal (∫ y, ‖(φ : G → ℂ) y - g y‖ ∂μ) = eLpNorm ((φ : G → ℂ) - g) 1 μ := by
        change ENNReal.ofReal (∫ y, ‖((φ : G → ℂ) - g) y‖ ∂μ) = eLpNorm ((φ : G → ℂ) - g) 1 μ
        rw [eLpNorm_one_eq_lintegral_enorm, ofReal_integral_norm_eq_lintegral_enorm
          ((L1.integrable_coeFn φ).sub hg_int)]
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1 ▸ hg_close)
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _),
        ENNReal.toReal_ofReal (div_nonneg hε.le (by positivity))] at h2
    have hmu_lt : μ Set.univ < ⊤ := isCompact_univ.measure_lt_top
    set Mμ : ℝ := (μ Set.univ).toReal
    have hMμ_nonneg : 0 ≤ Mμ := ENNReal.toReal_nonneg
    set η : ℝ := ε / (4 * ‖f‖ * (Mμ + 1))
    have hη_pos : 0 < η := by positivity
    -- Finite cover on compact G for uniform oscillation of g
    have hcov_ex : ∀ y : G, ∃ (Ux Vy : Set G), IsOpen Ux ∧ x0 ∈ Ux ∧ IsOpen Vy ∧ y ∈ Vy ∧
        ∀ x ∈ Ux, ∀ z ∈ Vy, ‖g (x⁻¹ * z) - g (x0⁻¹ * z)‖ < η := fun y => by
      have hcont_pair : Continuous (fun p : G × G => g (p.1⁻¹ * p.2)) :=
        hg_cont.comp (continuous_fst.inv.mul continuous_snd)
      have hnhds := (Metric.tendsto_nhds.mp (hcont_pair.continuousAt (x := (x0, y))))
        (η / 2) (half_pos hη_pos)
      rw [Filter.Eventually, nhds_prod_eq, Filter.mem_prod_iff] at hnhds
      obtain ⟨U1, hU1, V1, hV1, hUV⟩ := hnhds
      obtain ⟨Ux, hUx_sub, hUx_open, hx0U⟩ := mem_nhds_iff.mp hU1
      obtain ⟨Vy, hVy_sub, hVy_open, hyV⟩ := mem_nhds_iff.mp hV1
      refine ⟨Ux, Vy, hUx_open, hx0U, hVy_open, hyV, fun x hx z hz => ?_⟩
      have h1 : ‖g (x⁻¹ * z) - g (x0⁻¹ * y)‖ < η / 2 := by
        simpa [dist_eq_norm] using hUV (show (x, z) ∈ U1 ×ˢ V1 from ⟨hUx_sub hx, hVy_sub hz⟩)
      have h2 : ‖g (x0⁻¹ * z) - g (x0⁻¹ * y)‖ < η / 2 := by
        simpa [dist_eq_norm] using hUV (show (x0, z) ∈ U1 ×ˢ V1 from ⟨hUx_sub hx0U, hVy_sub hz⟩)
      calc ‖g (x⁻¹ * z) - g (x0⁻¹ * z)‖
          = ‖(g (x⁻¹ * z) - g (x0⁻¹ * y)) - (g (x0⁻¹ * z) - g (x0⁻¹ * y))‖ := by
            congr 1; ring
        _ ≤ ‖g (x⁻¹ * z) - g (x0⁻¹ * y)‖ + ‖g (x0⁻¹ * z) - g (x0⁻¹ * y)‖ := norm_sub_le _ _
        _ < η / 2 + η / 2 := add_lt_add h1 h2
        _ = η := add_halves η
    choose Ux Vy hUx_open hx0U hVy_open hyV hUV using hcov_ex
    obtain ⟨F, -, hFfin, hFcov⟩ := isCompact_univ.elim_finite_subcover_image
      (fun y _ => hVy_open y) (fun y _ => Set.mem_biUnion (Set.mem_univ y) (hyV y))
    let Utot : Set G := ⋂ y ∈ F, Ux y
    have hUtot_open : IsOpen Utot := hFfin.isOpen_biInter fun y _ => hUx_open y
    have hx0Utot : x0 ∈ Utot := Set.mem_iInter₂.mpr fun y _ => hx0U y
    refine Filter.eventually_iff_exists_mem.mpr ⟨Utot, hUtot_open.mem_nhds hx0Utot, fun x hx => ?_⟩
    rw [dist_eq_norm, hpsi_eq x, hpsi_eq x0, ← integral_sub (htrans_int x) (htrans_int x0)]
    have hdiff_le : ‖∫ y, (f y * φ (x⁻¹ * y) - f y * φ (x0⁻¹ * y)) ∂μ‖ ≤
        ‖f‖ * ∫ y, ‖φ (x⁻¹ * y) - φ (x0⁻¹ * y)‖ ∂μ := by
      have hsub_φ_int : Integrable (fun y => ‖φ (x⁻¹ * y) - φ (x0⁻¹ * y)‖) μ :=
        (((measurePreserving_mul_left μ x⁻¹).integrable_comp_of_integrable
          (L1.integrable_coeFn φ)).sub
          ((measurePreserving_mul_left μ x0⁻¹).integrable_comp_of_integrable
            (L1.integrable_coeFn φ))).norm
      calc ‖∫ y, (f y * φ (x⁻¹ * y) - f y * φ (x0⁻¹ * y)) ∂μ‖
          ≤ ∫ y, ‖f y * φ (x⁻¹ * y) - f y * φ (x0⁻¹ * y)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ y, ‖f‖ * ‖φ (x⁻¹ * y) - φ (x0⁻¹ * y)‖ ∂μ := by
          refine integral_mono_ae ((htrans_int x).sub (htrans_int x0)).norm
            (hsub_φ_int.const_mul ‖f‖) ?_
          filter_upwards [ae_norm_le_lp_norm f] with y hy
          rw [← mul_sub, norm_mul]
          exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
        _ = ‖f‖ * ∫ y, ‖φ (x⁻¹ * y) - φ (x0⁻¹ * y)‖ ∂μ := integral_const_mul _ _
    have hg_osc : ∀ z : G, ‖g (x⁻¹ * z) - g (x0⁻¹ * z)‖ ≤ η := fun z => by
      obtain ⟨y, hyF, hzVy⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ z))
      exact (hUV y x (Set.mem_iInter₂.mp hx y hyF) z hzVy).le
    have hI1 : Integrable (fun y => ‖(φ : G → ℂ) (x⁻¹ * y) - g (x⁻¹ * y)‖) μ :=
      (measurePreserving_mul_left μ x⁻¹).integrable_comp_of_integrable hsub_int
    have hI2 : Integrable (fun y => ‖g (x⁻¹ * y) - g (x0⁻¹ * y)‖) μ :=
      (((measurePreserving_mul_left μ x⁻¹).integrable_comp_of_integrable hg_int).sub
        ((measurePreserving_mul_left μ x0⁻¹).integrable_comp_of_integrable hg_int)).norm
    have hI3 : Integrable (fun y => ‖g (x0⁻¹ * y) - (φ : G → ℂ) (x0⁻¹ * y)‖) μ := by
      have := (measurePreserving_mul_left μ x0⁻¹).integrable_comp_of_integrable hsub_int
      refine this.congr (Eventually.of_forall fun y => norm_sub_rev _ _)
    have htri_int : ∫ y, ‖φ (x⁻¹ * y) - φ (x0⁻¹ * y)‖ ∂μ ≤
        (∫ y, ‖(φ : G → ℂ) (x⁻¹ * y) - g (x⁻¹ * y)‖ ∂μ) +
        (∫ y, ‖g (x⁻¹ * y) - g (x0⁻¹ * y)‖ ∂μ) +
        (∫ y, ‖g (x0⁻¹ * y) - (φ : G → ℂ) (x0⁻¹ * y)‖ ∂μ) := by
      have hI12 : Integrable (fun y => ‖(φ : G → ℂ) (x⁻¹ * y) - g (x⁻¹ * y)‖ +
          ‖g (x⁻¹ * y) - g (x0⁻¹ * y)‖) μ := hI1.add hI2
      rw [← integral_add hI1 hI2, ← integral_add hI12 hI3]
      refine integral_mono (((measurePreserving_mul_left μ x⁻¹).integrable_comp_of_integrable
        (L1.integrable_coeFn φ)).sub
        ((measurePreserving_mul_left μ x0⁻¹).integrable_comp_of_integrable
          (L1.integrable_coeFn φ))).norm (hI12.add hI3) fun y => ?_
      have h1 := norm_sub_le (φ (x⁻¹ * y) - g (x⁻¹ * y)) (φ (x0⁻¹ * y) - g (x⁻¹ * y))
      have h2 := norm_sub_le (g (x⁻¹ * y) - g (x0⁻¹ * y)) (φ (x0⁻¹ * y) - g (x0⁻¹ * y))
      calc ‖φ (x⁻¹ * y) - φ (x0⁻¹ * y)‖
          = ‖(φ (x⁻¹ * y) - g (x⁻¹ * y)) + (g (x⁻¹ * y) - g (x0⁻¹ * y)) +
              (g (x0⁻¹ * y) - φ (x0⁻¹ * y))‖ := by
            congr 1; ring
        _ ≤ ‖(φ (x⁻¹ * y) - g (x⁻¹ * y)) + (g (x⁻¹ * y) - g (x0⁻¹ * y))‖ +
            ‖g (x0⁻¹ * y) - φ (x0⁻¹ * y)‖ := norm_add_le _ _
        _ ≤ ‖φ (x⁻¹ * y) - g (x⁻¹ * y)‖ + ‖g (x⁻¹ * y) - g (x0⁻¹ * y)‖ +
            ‖g (x0⁻¹ * y) - φ (x0⁻¹ * y)‖ := by
          linarith [norm_add_le (φ (x⁻¹ * y) - g (x⁻¹ * y)) (g (x⁻¹ * y) - g (x0⁻¹ * y))]
    have h1_le : ∫ y, ‖(φ : G → ℂ) (x⁻¹ * y) - g (x⁻¹ * y)‖ ∂μ ≤ ε / (4 * ‖f‖) := by
      rw [integral_mul_left_eq_self (fun y => ‖(φ : G → ℂ) y - g y‖) x⁻¹]; exact hsub_bound
    have h3_le : ∫ y, ‖g (x0⁻¹ * y) - (φ : G → ℂ) (x0⁻¹ * y)‖ ∂μ ≤ ε / (4 * ‖f‖) := by
      have heq : (fun y => ‖g (x0⁻¹ * y) - (φ : G → ℂ) (x0⁻¹ * y)‖) =
          (fun y => ‖(φ : G → ℂ) (x0⁻¹ * y) - g (x0⁻¹ * y)‖) := funext fun y => norm_sub_rev _ _
      rw [heq, integral_mul_left_eq_self (fun y => ‖(φ : G → ℂ) y - g y‖) x0⁻¹]
      exact hsub_bound
    have h2_le : ∫ y, ‖g (x⁻¹ * y) - g (x0⁻¹ * y)‖ ∂μ ≤ ε / (4 * ‖f‖) := by
      calc ∫ y, ‖g (x⁻¹ * y) - g (x0⁻¹ * y)‖ ∂μ
          ≤ ∫ _y, η ∂μ := integral_mono hI2 (integrable_const η) hg_osc
        _ = Mμ * η := by simp [Mμ, Measure.real]
        _ ≤ (Mμ + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
        _ = ε / (4 * ‖f‖) := by
          simp only [η]
          field_simp
    have hsum_lt : ‖f‖ * ∫ y, ‖φ (x⁻¹ * y) - φ (x0⁻¹ * y)‖ ∂μ < ε := by
      have htot : ∫ y, ‖φ (x⁻¹ * y) - φ (x0⁻¹ * y)‖ ∂μ ≤ (3 : ℝ) * (ε / (4 * ‖f‖)) := by linarith
      calc ‖f‖ * ∫ y, ‖φ (x⁻¹ * y) - φ (x0⁻¹ * y)‖ ∂μ
          ≤ ‖f‖ * ((3 : ℝ) * (ε / (4 * ‖f‖))) := mul_le_mul_of_nonneg_left htot hfpos.le
        _ = (3 / 4 : ℝ) * ε := by field_simp
        _ < ε := by linarith
    exact lt_of_le_of_lt hdiff_le hsum_lt
  · -- Tendsto along cocompact G = ⊥
    have hbot : cocompact G = ⊥ :=
      Filter.empty_mem_iff_bot.mp (by
        have h := Filter.hasBasis_cocompact.mem_of_mem
          (isCompact_univ : IsCompact (Set.univ : Set G))
        rwa [Set.compl_univ] at h)
    rw [hbot]
    exact tendsto_bot

lemma part2b_circle_non_l1 :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (μ : Measure G) (_ : μ.IsHaarMeasure) (_ : μ.Regular)
      (n : StrongDual ℂ (Lp ℂ ⊤ μ)),
        Infinite G ∧ HasC0Orbit μ n ∧ ¬ IsL1Functional μ n := by
  classical
  let : MeasurableSpace Circle := borel Circle
  let : BorelSpace Circle := ⟨rfl⟩
  let μ : Measure Circle := Measure.haar
  -- Step 1: Circle is infinite
  have hinf_circle : Infinite Circle := by
    refine Infinite.of_injective (fun k : ℕ => Circle.exp (1 / ((k : ℝ) + 1))) ?_
    intro k m hkm
    set ak : ℝ := 1 / ((k : ℝ) + 1)
    set am : ℝ := 1 / ((m : ℝ) + 1)
    have hcoe : Complex.exp ((ak : ℂ) * Complex.I) = Complex.exp ((am : ℂ) * Complex.I) := by
      rw [← Circle.coe_exp ak, ← Circle.coe_exp am]
      exact congrArg Subtype.val hkm
    rw [Complex.exp_eq_exp_iff_exists_int] at hcoe
    obtain ⟨z, hz⟩ := hcoe
    have hre : ak = am + (z : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hz
      simpa [Complex.mul_im, Complex.add_im] using this
    have hk_le : ak ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hm_le : am ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hk_pos : (0 : ℝ) < ak := by positivity
    have hm_pos : (0 : ℝ) < am := by positivity
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hz0 : z = 0 := by
      by_contra hzne
      have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hzne
      rcases le_or_gt (0 : ℝ) (z : ℝ) with hzpos | hzneg
      · have : (1 : ℝ) ≤ (z : ℝ) := by rwa [abs_of_nonneg hzpos] at h1
        nlinarith
      · have : (z : ℝ) ≤ -1 := by
          have := abs_of_neg hzneg; linarith
        nlinarith
    rw [hz0] at hre
    simp only [Int.cast_zero, zero_mul, add_zero] at hre
    have hinv : (k : ℝ) + 1 = (m : ℝ) + 1 := by
      have := congrArg Inv.inv hre
      simpa [ak, am] using this
    exact Nat.cast_injective (by linarith : (k : ℝ) = (m : ℝ))
  -- Step 2: Singletons have Haar measure 0
  have htot_lt : μ Set.univ < ⊤ := isCompact_univ.measure_lt_top
  have htot_pos : 0 < (μ Set.univ).toReal :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos μ ⟨1, trivial⟩).ne' htot_lt.ne
  have hsing_zero : ∀ a : Circle, μ {a} = 0 := by
    intro a
    by_contra hne
    have hpos : 0 < (μ {a}).toReal :=
      ENNReal.toReal_pos hne (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) htot_lt).ne
    obtain ⟨N, hN⟩ := exists_nat_gt ((μ Set.univ).toReal / (μ {a}).toReal)
    obtain ⟨F, hFcard⟩ := Infinite.exists_subset_card_eq Circle N
    have hsum : μ (F : Set Circle) = (N : ENNReal) * μ {a} := by
      have hF_eq : (F : Set Circle) = ⋃ x ∈ F, ({x} : Set Circle) := by ext y; simp
      rw [hF_eq,
        measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
          (fun x _ => measurableSet_singleton x)]
      have hterm : ∀ x : Circle, μ {x} = μ {a} := fun x => by
        rw [show ({x} : Set Circle) = (fun y => (x * a⁻¹)⁻¹ * y) ⁻¹' {a} by
          ext y; simp [inv_mul_eq_iff_eq_mul, mul_assoc]]
        exact (measurePreserving_mul_left μ (x * a⁻¹)⁻¹).measure_preimage
          (measurableSet_singleton a).nullMeasurableSet
      simp only [hterm, Finset.sum_const, nsmul_eq_mul, hFcard]
    have hle_enn : (N : ENNReal) * μ {a} ≤ μ Set.univ := hsum ▸ measure_mono (Set.subset_univ _)
    have hle_real : (N : ℝ) * (μ {a}).toReal ≤ (μ Set.univ).toReal := by
      have h1 := ENNReal.toReal_mono htot_lt.ne hle_enn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
    have hlt_real : (μ Set.univ).toReal < (N : ℝ) * (μ {a}).toReal := (div_lt_iff₀ hpos).mp hN
    linarith
  -- Step 3: Dense sequence on Circle & open dense set U with μ U ≤ (1/4) μ univ
  obtain ⟨eQ, heQ_surj⟩ := exists_surjective_nat ℚ
  let q : ℕ → Circle := fun k => Circle.exp (eQ k : ℝ)
  have hq_dense : Dense (Set.range q) := by
    have hexp_surj : Function.Surjective (Circle.exp : ℝ → Circle) := fun z => by
      refine ⟨Complex.arg (z : ℂ), Subtype.ext ?_⟩
      rw [Circle.coe_exp]
      have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
      rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
      exact h
    rw [dense_iff_inter_open]
    intro O hO ⟨z, hzO⟩
    obtain ⟨t, rfl⟩ := hexp_surj z
    have hpre_open : IsOpen (Circle.exp ⁻¹' O) := hO.preimage Circle.exp.continuous
    have hRat : Dense (Set.range (Rat.cast : ℚ → ℝ)) := Rat.denseRange_cast
    obtain ⟨x, hxO, hxR⟩ := hRat.inter_open_nonempty _ hpre_open ⟨t, hzO⟩
    obtain ⟨r, rfl⟩ := hxR
    obtain ⟨k, rfl⟩ := heQ_surj r
    exact ⟨q k, hxO, ⟨k, rfl⟩⟩
  set Vtot : ℝ := (μ Set.univ).toReal
  have hV_ex : ∀ k : ℕ, ∃ Vk : Set Circle, IsOpen Vk ∧ q k ∈ Vk ∧
      μ Vk < ENNReal.ofReal (Vtot / (2 : ℝ) ^ (k + 3)) := fun k => by
    have hlt : μ {q k} < ENNReal.ofReal (Vtot / (2 : ℝ) ^ (k + 3)) := by
      rw [hsing_zero]; exact ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨Vk, hsub, hopen, hltV⟩ := Set.exists_isOpen_lt_of_lt {q k} _ hlt
    exact ⟨Vk, hopen, hsub rfl, hltV⟩
  choose V hV_open hqV hV_meas using hV_ex
  let U : Set Circle := ⋃ k : ℕ, V k
  have hU_open : IsOpen U := isOpen_iUnion hV_open
  have hU_dense : Dense U := hq_dense.mono (by
    rintro _ ⟨k, rfl⟩; exact Set.mem_iUnion.mpr ⟨k, hqV k⟩)
  have hU_meas_le : (μ U).toReal ≤ Vtot / 4 := by
    have hpart : ∀ N : ℕ, μ (⋃ k ∈ Finset.range N, V k) ≤ ENNReal.ofReal (Vtot / 4) := by
      intro N
      calc μ (⋃ k ∈ Finset.range N, V k)
          ≤ ∑ k ∈ Finset.range N, μ (V k) := measure_biUnion_finset_le _ _
        _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal (Vtot / (2 : ℝ) ^ (k + 3)) :=
            Finset.sum_le_sum fun k _ => (hV_meas k).le
        _ = ENNReal.ofReal (∑ k ∈ Finset.range N, Vtot / (2 : ℝ) ^ (k + 3)) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
        _ ≤ ENNReal.ofReal (Vtot / 4) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hgeom : ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
              have halg : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
              linarith
            have hrew : ∑ k ∈ Finset.range N, Vtot / (2 : ℝ) ^ (k + 3) =
                (Vtot / 8) * ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [pow_add, one_div_pow]
              ring
            rw [hrew]
            nlinarith
    have hU_eq : U = ⋃ N : ℕ, (⋃ k ∈ Finset.range N, V k) := by
      ext y
      simp only [U, Set.mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k + 1, k, Nat.lt_succ_self k, hk⟩
      · rintro ⟨_, k, _, hk⟩; exact ⟨k, hk⟩
    have hmono : Monotone (fun N : ℕ => ⋃ k ∈ Finset.range N, V k) := fun a b hab =>
      Set.biUnion_subset_biUnion_left (Finset.range_mono hab)
    have hU_enn : μ U ≤ ENNReal.ofReal (Vtot / 4) := by
      rw [hU_eq, hmono.measure_iUnion]
      exact iSup_le hpart
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU_enn
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  -- Step 4: Ultrafilter functional λ₀ assigning 1 to every translate of 1_U
  let W (F : Finset Circle) : Set Circle := ⋂ x ∈ F, (fun y => x * y) ⁻¹' U
  have hW_props : ∀ F : Finset Circle, IsOpen (W F) ∧ Dense (W F) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      simp only [W, Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
      exact ⟨isOpen_univ, dense_univ⟩
    | @insert a F _ ih =>
      have heq : W (insert a F) = ((fun y => a * y) ⁻¹' U) ∩ W F := by
        ext y; simp [W]
      rw [heq]
      have ha_open : IsOpen ((fun y => a * y) ⁻¹' U) := hU_open.preimage (continuous_const_mul a)
      have ha_dense : Dense ((fun y => a * y) ⁻¹' U) := by
        rw [dense_iff_inter_open]
        intro O hO ⟨y, hyO⟩
        obtain ⟨z, hzO, hzU⟩ := hU_dense.inter_open_nonempty ((Homeomorph.mulLeft a) '' O)
          ((Homeomorph.mulLeft a).isOpenMap O hO) ⟨a * y, y, hyO, rfl⟩
        obtain ⟨w, hwO, rfl⟩ := hzO
        exact ⟨w, hwO, hzU⟩
      exact ⟨ha_open.inter ih.1, ha_dense.inter_of_isOpen_left ih.2 ha_open⟩
  have hW_pos : ∀ F : Finset Circle, 0 < (μ (W F)).toReal := fun F => by
    have hne : (W F).Nonempty := (hW_props F).2.nonempty
    exact ENNReal.toReal_pos ((hW_props F).1.measure_pos μ hne).ne'
      (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) htot_lt).ne
  let ℓ₀ (F : Finset Circle) (f : Lp ℂ ⊤ μ) : ℂ :=
    (((μ (W F)).toReal : ℝ) : ℂ)⁻¹ * ∫ y in W F, f y ∂μ
  have hℓ₀_int : ∀ (F : Finset Circle) (f : Lp ℂ ⊤ μ), IntegrableOn (f : Circle → ℂ) (W F) μ :=
    fun F f => by
      have hfin : μ (W F) < ⊤ := lt_of_le_of_lt (measure_mono (Set.subset_univ _)) htot_lt
      refine (integrableOn_const (hs := hfin.ne) (C := ‖f‖)).mono'
        (Lp.aestronglyMeasurable f).restrict ?_
      exact ae_restrict_of_ae (ae_norm_le_lp_norm f)
  have hℓ₀_bound : ∀ (F : Finset Circle) (f : Lp ℂ ⊤ μ), ‖ℓ₀ F f‖ ≤ ‖f‖ := fun F f => by
    have hpos := hW_pos F
    simp only [ℓ₀, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have hint : ‖∫ y in W F, f y ∂μ‖ ≤ (μ (W F)).toReal * ‖f‖ := by
      calc ‖∫ y in W F, f y ∂μ‖
          ≤ ∫ y in W F, ‖f y‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _y in W F, ‖f‖ ∂μ := by
          refine setIntegral_mono_ae_restrict (hℓ₀_int F f).norm
            (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
              htot_lt).ne))
            (ae_restrict_of_ae (ae_norm_le_lp_norm f))
        _ = (μ (W F)).toReal * ‖f‖ := by simp [Measure.real]
    calc ((μ (W F)).toReal)⁻¹ * ‖∫ y in W F, f y ∂μ‖
        ≤ ((μ (W F)).toReal)⁻¹ * ((μ (W F)).toReal * ‖f‖) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hpos.le)
      _ = ‖f‖ := inv_mul_cancel_left₀ hpos.ne' ‖f‖
  have hℓ₀_add : ∀ F f g, ℓ₀ F (f + g) = ℓ₀ F f + ℓ₀ F g := fun F f g => by
    simp only [ℓ₀, ← mul_add]
    congr 1
    rw [← integral_add (hℓ₀_int F f) (hℓ₀_int F g)]
    refine setIntegral_congr_ae (hW_props F).1.measurableSet ?_
    filter_upwards [Lp.coeFn_add f g] with y hy _; exact hy
  have hℓ₀_smul : ∀ F (c : ℂ) f, ℓ₀ F (c • f) = c * ℓ₀ F f := fun F c f => by
    simp only [ℓ₀]
    have h1 : ∫ y in W F, (c • f : Lp ℂ ⊤ μ) y ∂μ = c * ∫ y in W F, f y ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_ae (hW_props F).1.measurableSet ?_
      filter_upwards [Lp.coeFn_smul c f] with y hy _; exact hy
    rw [h1]; ring
  have hℓ₀_one : ∀ F, ℓ₀ F (constLinf μ 1) = 1 := fun F => by
    have hpos := hW_pos F
    have h1 : ∫ y in W F, (constLinf μ 1 : Circle → ℂ) y ∂μ = ((μ (W F)).toReal : ℂ) := by
      have heq : ∫ y in W F, (constLinf μ 1 : Circle → ℂ) y ∂μ = ∫ _y in W F, (1 : ℂ) ∂μ := by
        refine setIntegral_congr_ae (hW_props F).1.measurableSet ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_top_const (1 : ℂ))] with y hy _; exact hy
      rw [heq, setIntegral_const, Complex.real_smul, mul_one, Measure.real]
    simp only [ℓ₀, h1]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')
  have hU_mem : MemLp (U.indicator (fun _ => (1 : ℂ))) ⊤ μ :=
    memLp_top_of_bound (measurable_const.indicator hU_open.measurableSet).aestronglyMeasurable 1
      (Eventually.of_forall fun y => by
        by_cases hy : y ∈ U <;> simp [Set.indicator, hy])
  let uLp : Lp ℂ ⊤ μ := hU_mem.toLp (U.indicator (fun _ => (1 : ℂ)))
  have hℓ₀_uLp : ∀ (F : Finset Circle) (x : Circle), x ∈ F →
      ℓ₀ F (leftTranslateLinf μ x uLp) = 1 := fun F x hx => by
    have hpos := hW_pos F
    have h1 : ∫ y in W F, (leftTranslateLinf μ x uLp : Circle → ℂ) y ∂μ =
        ((μ (W F)).toReal : ℂ) := by
      have heq : ∫ y in W F, (leftTranslateLinf μ x uLp : Circle → ℂ) y ∂μ =
          ∫ _y in W F, (1 : ℂ) ∂μ := by
        refine setIntegral_congr_ae (hW_props F).1.measurableSet ?_
        have ha1 := coeFn_leftTranslateLinf μ x uLp
        have ha2 := (measurePreserving_mul_left μ x).quasiMeasurePreserving.ae_eq_comp
          hU_mem.coeFn_toLp
        filter_upwards [ha1, ha2] with y hy1 hy2 hyW
        dsimp only [Function.comp] at hy2
        rw [hy1, show (uLp : Circle → ℂ) (x * y) = U.indicator (fun _ => (1 : ℂ)) (x * y) from hy2]
        have hxy : x * y ∈ U := Set.mem_iInter₂.mp hyW x hx
        simp [Set.indicator_of_mem hxy]
      rw [heq, setIntegral_const, Complex.real_smul, mul_one, Measure.real]
    simp only [ℓ₀, h1]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')
  obtain ⟨𝒰₀, h𝒰₀⟩ := exists_ultrafilter_le (atTop : Filter (Finset Circle))
  let lam0 (f : Lp ℂ ⊤ μ) : ℂ := uLim 𝒰₀ (fun F => ℓ₀ F f)
  have hlam0_bound : ∀ f, ‖lam0 f‖ ≤ ‖f‖ := fun f => norm_uLim_le 𝒰₀ (fun F => hℓ₀_bound F f)
  have hlam0_add : ∀ f g, lam0 (f + g) = lam0 f + lam0 g := fun f g => by
    simp only [lam0, hℓ₀_add]
    exact uLim_add 𝒰₀ ⟨‖f‖, fun F => hℓ₀_bound F f⟩ ⟨‖g‖, fun F => hℓ₀_bound F g⟩
  have hlam0_smul : ∀ (c : ℂ) f, lam0 (c • f) = c * lam0 f := fun c f => by
    simp only [lam0, hℓ₀_smul]
    exact uLim_smul 𝒰₀ c ⟨‖f‖, fun F => hℓ₀_bound F f⟩
  have hlam0_one : lam0 (constLinf μ 1) = 1 := by
    simp only [lam0, hℓ₀_one, uLim_const]
  have hlam0_uLp : ∀ x : Circle, lam0 (leftTranslateLinf μ x uLp) = 1 := fun x => by
    have hev : ∀ᶠ F in (𝒰₀ : Filter (Finset Circle)), ℓ₀ F (leftTranslateLinf μ x uLp) = 1 :=
      h𝒰₀ (Filter.eventually_atTop.mpr ⟨{x}, fun F hF =>
        hℓ₀_uLp F x (hF (Finset.mem_singleton_self x))⟩)
    rw [show lam0 (leftTranslateLinf μ x uLp) = uLim 𝒰₀ (fun _ => (1 : ℂ)) from
      uLim_congr 𝒰₀ ⟨‖leftTranslateLinf μ x uLp‖, fun F => hℓ₀_bound F _⟩ hev, uLim_const]
  -- Step 5: Følner averaging over commuting 1D steps to obtain left-invariant n
  let stepOp (M : ℕ) (a : Circle) (Φ : Lp ℂ ⊤ μ → ℂ) (f : Lp ℂ ⊤ μ) : ℂ :=
    (((M : ℂ) + 1)⁻¹) * ∑ j ∈ Finset.range (M + 1), Φ (leftTranslateLinf μ (a ^ j) f)
  have hstep_bound : ∀ M a (Φ : Lp ℂ ⊤ μ → ℂ), (∀ g, ‖Φ g‖ ≤ ‖g‖) →
      ∀ f, ‖stepOp M a Φ f‖ ≤ ‖f‖ := fun M a Φ hΦ f => by
    have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    simp only [stepOp, norm_mul, norm_inv]
    have hnormM : ‖(M : ℂ) + 1‖ = (M : ℝ) + 1 := by
      rw [show (M : ℂ) + 1 = (((M : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
    rw [hnormM]
    have hsum : ‖∑ j ∈ Finset.range (M + 1), Φ (leftTranslateLinf μ (a ^ j) f)‖ ≤
        ((M : ℝ) + 1) * ‖f‖ := by
      calc ‖∑ j ∈ Finset.range (M + 1), Φ (leftTranslateLinf μ (a ^ j) f)‖
          ≤ ∑ j ∈ Finset.range (M + 1), ‖Φ (leftTranslateLinf μ (a ^ j) f)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (M + 1), ‖f‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc ‖Φ (leftTranslateLinf μ (a ^ j) f)‖ ≤ ‖leftTranslateLinf μ (a ^ j) f‖ := hΦ _
            _ = ‖f‖ := Lp.norm_compMeasurePreserving f _
        _ = ((M : ℝ) + 1) * ‖f‖ := by simp [Nat.cast_add]
    calc ((M : ℝ) + 1)⁻¹ * ‖∑ j ∈ Finset.range (M + 1), Φ (leftTranslateLinf μ (a ^ j) f)‖
        ≤ ((M : ℝ) + 1)⁻¹ * (((M : ℝ) + 1) * ‖f‖) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hMpos.le)
      _ = ‖f‖ := inv_mul_cancel_left₀ hMpos.ne' ‖f‖
  have hstep_tele : ∀ M a (Φ : Lp ℂ ⊤ μ → ℂ), (∀ g, ‖Φ g‖ ≤ ‖g‖) →
      ∀ f, ‖stepOp M a Φ (leftTranslateLinf μ a f) - stepOp M a Φ f‖ ≤
        (2 / ((M : ℝ) + 1)) * ‖f‖ := fun M a Φ hΦ f => by
    have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hdiff : stepOp M a Φ (leftTranslateLinf μ a f) - stepOp M a Φ f =
        (((M : ℂ) + 1)⁻¹) *
          (Φ (leftTranslateLinf μ (a ^ (M + 1)) f) - Φ (leftTranslateLinf μ (a ^ 0) f)) := by
      simp only [stepOp, ← mul_sub]
      congr 1
      have h1 : ∀ j, leftTranslateLinf μ (a ^ j) (leftTranslateLinf μ a f) =
          leftTranslateLinf μ (a ^ (j + 1)) f := fun j => by
        rw [leftTranslateLinf_comp, mul_comm a (a ^ j), ← pow_succ]
      simp only [h1, ← Finset.sum_sub_distrib]
      exact Finset.sum_range_sub (fun j => Φ (leftTranslateLinf μ (a ^ j) f)) (M + 1)
    rw [hdiff, norm_mul, norm_inv]
    have hnormM : ‖(M : ℂ) + 1‖ = (M : ℝ) + 1 := by
      rw [show (M : ℂ) + 1 = (((M : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
    rw [hnormM]
    have h2 : ‖Φ (leftTranslateLinf μ (a ^ (M + 1)) f) - Φ (leftTranslateLinf μ (a ^ 0) f)‖ ≤
        2 * ‖f‖ := by
      calc ‖Φ (leftTranslateLinf μ (a ^ (M + 1)) f) - Φ (leftTranslateLinf μ (a ^ 0) f)‖
          ≤ ‖Φ (leftTranslateLinf μ (a ^ (M + 1)) f)‖ + ‖Φ (leftTranslateLinf μ (a ^ 0) f)‖ :=
            norm_sub_le _ _
        _ ≤ ‖leftTranslateLinf μ (a ^ (M + 1)) f‖ + ‖leftTranslateLinf μ (a ^ 0) f‖ :=
            add_le_add (hΦ _) (hΦ _)
        _ = ‖f‖ + ‖f‖ := by
            rw [leftTranslateLinf, Lp.norm_compMeasurePreserving,
              leftTranslateLinf, Lp.norm_compMeasurePreserving]
        _ = 2 * ‖f‖ := by ring
    calc ((M : ℝ) + 1)⁻¹ *
          ‖Φ (leftTranslateLinf μ (a ^ (M + 1)) f) - Φ (leftTranslateLinf μ (a ^ 0) f)‖
        ≤ ((M : ℝ) + 1)⁻¹ * (2 * ‖f‖) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hMpos.le)
      _ = (2 / ((M : ℝ) + 1)) * ‖f‖ := by ring
  let foldOp (M : ℕ) (l : List Circle) (Φ : Lp ℂ ⊤ μ → ℂ) : Lp ℂ ⊤ μ → ℂ :=
    l.foldr (stepOp M) Φ
  have hfold_bound : ∀ M l Φ, (∀ g, ‖Φ g‖ ≤ ‖g‖) → ∀ f, ‖foldOp M l Φ f‖ ≤ ‖f‖ := by
    intro M l Φ hΦ
    induction l with
    | nil => exact hΦ
    | cons a t ih => exact hstep_bound M a _ ih
  have hfold_add : ∀ M l Φ, (∀ f g, Φ (f + g) = Φ f + Φ g) →
      ∀ f g, foldOp M l Φ (f + g) = foldOp M l Φ f + foldOp M l Φ g := by
    intro M l Φ hΦ
    induction l with
    | nil => exact hΦ
    | cons a t ih =>
      intro f g
      simp only [foldOp, List.foldr_cons, stepOp, leftTranslateLinf_add, ih,
        Finset.sum_add_distrib, mul_add]
  have hfold_smul : ∀ M l Φ, (∀ (c : ℂ) f, Φ (c • f) = c * Φ f) →
      ∀ (c : ℂ) f, foldOp M l Φ (c • f) = c * foldOp M l Φ f := by
    intro M l Φ hΦ
    induction l with
    | nil => exact hΦ
    | cons a t ih =>
      intro c f
      simp only [foldOp, List.foldr_cons, stepOp, leftTranslateLinf_smul, ih, ← Finset.mul_sum]
      ring
  have hfold_one : ∀ M l Φ, Φ (constLinf μ 1) = 1 →
      foldOp M l Φ (constLinf μ 1) = 1 := by
    intro M l Φ hΦ
    induction l with
    | nil => exact hΦ
    | cons a t ih =>
      have hMne : (M : ℂ) + 1 ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero M
      simp only [foldOp, List.foldr_cons, stepOp, leftTranslateLinf_const, ih, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      exact inv_mul_cancel₀ hMne
  have hfold_uLp : ∀ M l Φ, (∀ x : Circle, Φ (leftTranslateLinf μ x uLp) = 1) →
      ∀ x : Circle, foldOp M l Φ (leftTranslateLinf μ x uLp) = 1 := by
    intro M l Φ hΦ
    induction l with
    | nil => exact hΦ
    | cons a t ih =>
      intro x
      have hMne : (M : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
      simp only [foldOp, List.foldr_cons, stepOp, leftTranslateLinf_comp, ih, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      exact inv_mul_cancel₀ hMne
  have hfold_inv : ∀ M l Φ, (∀ g, ‖Φ g‖ ≤ ‖g‖) → ∀ x ∈ l, ∀ f,
      ‖foldOp M l Φ (leftTranslateLinf μ x f) - foldOp M l Φ f‖ ≤
        (2 / ((M : ℝ) + 1)) * ‖f‖ := by
    intro M l Φ hΦ
    induction l with
    | nil => intro x hx; cases hx
    | cons a t ih =>
      intro x hx f
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hstep_tele M x (foldOp M t Φ) (hfold_bound M t Φ hΦ) f
      · have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have hnormM : ‖(M : ℂ) + 1‖ = (M : ℝ) + 1 := by
          rw [show (M : ℂ) + 1 = (((M : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
        have hdiff : foldOp M (a :: t) Φ (leftTranslateLinf μ x f) - foldOp M (a :: t) Φ f =
            (((M : ℂ) + 1)⁻¹) * ∑ j ∈ Finset.range (M + 1),
              (foldOp M t Φ (leftTranslateLinf μ x (leftTranslateLinf μ (a ^ j) f)) -
                foldOp M t Φ (leftTranslateLinf μ (a ^ j) f)) := by
          simp only [foldOp, List.foldr_cons, stepOp, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [leftTranslateLinf_comp, leftTranslateLinf_comp, mul_comm x (a ^ j)]
        rw [hdiff, norm_mul, norm_inv, hnormM]
        have hsum : ‖∑ j ∈ Finset.range (M + 1),
            (foldOp M t Φ (leftTranslateLinf μ x (leftTranslateLinf μ (a ^ j) f)) -
              foldOp M t Φ (leftTranslateLinf μ (a ^ j) f))‖ ≤
            ((M : ℝ) + 1) * ((2 / ((M : ℝ) + 1)) * ‖f‖) := by
          calc ‖∑ j ∈ Finset.range (M + 1), _‖
              ≤ ∑ j ∈ Finset.range (M + 1),
                ‖foldOp M t Φ (leftTranslateLinf μ x (leftTranslateLinf μ (a ^ j) f)) -
                  foldOp M t Φ (leftTranslateLinf μ (a ^ j) f)‖ := norm_sum_le _ _
            _ ≤ ∑ _j ∈ Finset.range (M + 1), ((2 / ((M : ℝ) + 1)) * ‖f‖) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have h := ih x hxt (leftTranslateLinf μ (a ^ j) f)
              rwa [norm_leftTranslateLinf] at h
            _ = ((M : ℝ) + 1) * ((2 / ((M : ℝ) + 1)) * ‖f‖) := by simp [Nat.cast_add]
        calc ((M : ℝ) + 1)⁻¹ * ‖∑ j ∈ Finset.range (M + 1), _‖
            ≤ ((M : ℝ) + 1)⁻¹ * (((M : ℝ) + 1) * ((2 / ((M : ℝ) + 1)) * ‖f‖)) :=
              mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hMpos.le)
          _ = (2 / ((M : ℝ) + 1)) * ‖f‖ := inv_mul_cancel_left₀ hMpos.ne' _
  let avg (p : Finset Circle × ℕ) (f : Lp ℂ ⊤ μ) : ℂ := foldOp p.2 p.1.toList lam0 f
  obtain ⟨𝒰₁, h𝒰₁⟩ := exists_ultrafilter_le ((atTop : Filter (Finset Circle)) ×ˢ (atTop : Filter ℕ))
  let L : Lp ℂ ⊤ μ →ₗ[ℂ] ℂ :=
    { toFun := fun f => uLim 𝒰₁ (fun p => avg p f)
      map_add' := fun f g => by
        simp only [avg, hfold_add _ _ _ hlam0_add]
        exact uLim_add 𝒰₁ ⟨‖f‖, fun p => hfold_bound _ _ _ hlam0_bound f⟩
          ⟨‖g‖, fun p => hfold_bound _ _ _ hlam0_bound g⟩
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, smul_eq_mul, avg, hfold_smul _ _ _ hlam0_smul]
        exact uLim_smul 𝒰₁ c ⟨‖f‖, fun p => hfold_bound _ _ _ hlam0_bound f⟩ }
  let n : StrongDual ℂ (Lp ℂ ⊤ μ) :=
    L.mkContinuous 1 (fun f => by
      change ‖uLim 𝒰₁ (fun p => avg p f)‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact norm_uLim_le 𝒰₁ (fun p => hfold_bound p.2 p.1.toList lam0 hlam0_bound f))
  have hn_one : n (constLinf μ 1) = 1 := by
    change uLim 𝒰₁ (fun p => avg p (constLinf μ 1)) = 1
    simp only [avg, hfold_one _ _ _ hlam0_one, uLim_const]
  have hn_uLp : n uLp = 1 := by
    have h1 : uLp = leftTranslateLinf μ 1 uLp := (leftTranslateLinf_one μ uLp).symm
    rw [h1]
    change uLim 𝒰₁ (fun p => avg p (leftTranslateLinf μ 1 uLp)) = 1
    simp only [avg, hfold_uLp _ _ _ hlam0_uLp, uLim_const]
  have hn_inv : ∀ (x : Circle) (f : Lp ℂ ⊤ μ), psi μ n f x = n f := fun x f => by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨M0, hM0⟩ := exists_nat_gt (2 * ‖f‖ / ε)
    have hsub : psi μ n f x - n f =
        uLim 𝒰₁ (fun p => avg p (leftTranslateLinf μ x f) - avg p f) := by
      have ha : ∃ C, ∀ p, ‖avg p (leftTranslateLinf μ x f)‖ ≤ C :=
        ⟨‖f‖, fun p => by
          have := hfold_bound p.2 p.1.toList lam0 hlam0_bound (leftTranslateLinf μ x f)
          rwa [leftTranslateLinf, Lp.norm_compMeasurePreserving] at this⟩
      have hb : ∃ C, ∀ p, ‖-avg p f‖ ≤ C :=
        ⟨‖f‖, fun p => by simpa using hfold_bound p.2 p.1.toList lam0 hlam0_bound f⟩
      have hneg : uLim 𝒰₁ (fun p => -avg p f) = -uLim 𝒰₁ (fun p => avg p f) := by
        have := uLim_smul 𝒰₁ (-1 : ℂ) ⟨‖f‖, fun p => hfold_bound p.2 p.1.toList lam0 hlam0_bound f⟩
        simpa using this
      have hadd := uLim_add 𝒰₁ ha hb
      change uLim 𝒰₁ (fun p => avg p (leftTranslateLinf μ x f)) - uLim 𝒰₁ (fun p => avg p f) = _
      rw [sub_eq_add_neg, ← hneg, ← hadd]
      rfl
    rw [hsub]
    have hspec := uLim_spec 𝒰₁ (a := fun p => avg p (leftTranslateLinf μ x f) - avg p f)
      ⟨2 * ‖f‖, fun p => by
        calc ‖avg p (leftTranslateLinf μ x f) - avg p f‖
            ≤ ‖avg p (leftTranslateLinf μ x f)‖ + ‖avg p f‖ := norm_sub_le _ _
          _ ≤ ‖leftTranslateLinf μ x f‖ + ‖f‖ :=
              add_le_add (hfold_bound _ _ _ hlam0_bound _) (hfold_bound _ _ _ hlam0_bound _)
          _ = 2 * ‖f‖ := by rw [leftTranslateLinf, Lp.norm_compMeasurePreserving]; ring⟩
    refine le_of_tendsto hspec.norm ?_
    refine h𝒰₁ ?_
    change ∀ᶠ p : Finset Circle × ℕ in atTop ×ˢ atTop,
      ‖avg p (leftTranslateLinf μ x f) - avg p f‖ ≤ ε
    rw [Filter.eventually_prod_iff]
    refine ⟨fun F => x ∈ F,
      Filter.eventually_atTop.mpr ⟨{x}, fun F hF => hF (Finset.mem_singleton_self x)⟩,
      fun M => M0 ≤ M, Filter.eventually_atTop.mpr ⟨M0, fun _ h => h⟩, fun {F} hxF {M} hM => ?_⟩
    have hle := hfold_inv M F.toList lam0 hlam0_bound x (Finset.mem_toList.mpr hxF) f
    have hbound : (2 / ((M : ℝ) + 1)) * ‖f‖ ≤ ε := by
      have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have hlt : 2 * ‖f‖ < (M0 : ℝ) * ε := (div_lt_iff₀ hε).mp hM0
      have hleM : (M0 : ℝ) ≤ (M : ℝ) + 1 := by
        have : (M0 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
        linarith
      have hlt2 : 2 * ‖f‖ ≤ ((M : ℝ) + 1) * ε := by nlinarith
      rw [show (2 / ((M : ℝ) + 1)) * ‖f‖ = (2 * ‖f‖) / ((M : ℝ) + 1) by ring, div_le_iff₀ hMpos]
      linarith
    exact hle.trans hbound
  -- Step 6: HasC0Orbit and ¬ IsL1Functional via Fubini
  have hn_c0 : HasC0Orbit μ n := fun f => by
    refine ⟨?_, ?_⟩
    · have : psi μ n f = fun _ => n f := funext fun x => hn_inv x f
      rw [this]; exact continuous_const
    · have hbot : cocompact Circle = ⊥ :=
        Filter.empty_mem_iff_bot.mp (by
          have h := Filter.hasBasis_cocompact.mem_of_mem
            (isCompact_univ : IsCompact (Set.univ : Set Circle))
          rwa [Set.compl_univ] at h)
      rw [hbot]; exact tendsto_bot
  have hn_not_l1 : ¬ IsL1Functional μ n := by
    rintro ⟨φ, hφ⟩
    have hint_φ : ∫ y, φ y ∂μ = 1 := by
      have h1 := hn_one
      rw [hφ] at h1
      have heq : ∫ y, (constLinf μ 1 : Circle → ℂ) y * φ y ∂μ = ∫ y, φ y ∂μ := by
        refine integral_congr_ae ?_
        have hc : (constLinf μ 1 : Circle → ℂ) =ᵐ[μ] (fun _ => (1 : ℂ)) :=
          MemLp.coeFn_toLp (memLp_top_const (1 : ℂ))
        filter_upwards [hc] with y hy
        rw [hy, one_mul]
      exact heq.symm.trans h1
    have htrans_one : ∀ x : Circle,
        ∫ y, U.indicator (fun _ => (1 : ℂ)) (x * y) * φ y ∂μ = 1 := fun x => by
      have h1 : psi μ n uLp x = 1 := by rw [hn_inv x uLp, hn_uLp]
      rw [psi, hφ] at h1
      have heq : ∫ y, (leftTranslateLinf μ x uLp : Circle → ℂ) y * φ y ∂μ =
          ∫ y, U.indicator (fun _ => (1 : ℂ)) (x * y) * φ y ∂μ := by
        refine integral_congr_ae ?_
        have ha1 := coeFn_leftTranslateLinf μ x uLp
        have ha2 := (measurePreserving_mul_left μ x).quasiMeasurePreserving.ae_eq_comp
          hU_mem.coeFn_toLp
        filter_upwards [ha1, ha2] with y hy1 hy2
        dsimp only [Function.comp] at hy2
        rw [hy1, show (uLp : Circle → ℂ) (x * y) = U.indicator (fun _ => (1 : ℂ)) (x * y) from hy2]
      exact heq.symm.trans h1
    have hprod_int : Integrable (Function.uncurry fun x y : Circle =>
        U.indicator (fun _ => (1 : ℂ)) (x * y) * φ y) (μ.prod μ) := by
      have hdom : Integrable (fun p : Circle × Circle => ‖φ p.2‖) (μ.prod μ) :=
        ((L1.integrable_coeFn φ).norm.comp_snd μ)
      have hmeas1 : Measurable (fun p : Circle × Circle =>
          U.indicator (fun _ => (1 : ℂ)) (p.1 * p.2)) :=
        (measurable_const.indicator hU_open.measurableSet).comp continuous_mul.measurable
      have hmeas2 : AEStronglyMeasurable (fun p : Circle × Circle => φ p.2) (μ.prod μ) :=
        (Lp.aestronglyMeasurable φ).comp_snd
      refine hdom.mono' (hmeas1.aestronglyMeasurable.mul hmeas2) (Eventually.of_forall fun p => ?_)
      change ‖U.indicator (fun _ => (1 : ℂ)) (p.1 * p.2) * φ p.2‖ ≤ ‖φ p.2‖
      rw [norm_mul]
      have h1 : ‖U.indicator (fun _ => (1 : ℂ)) (p.1 * p.2)‖ ≤ 1 := by
        by_cases h : p.1 * p.2 ∈ U <;> simp [Set.indicator, h]
      calc ‖U.indicator (fun _ => (1 : ℂ)) (p.1 * p.2)‖ * ‖φ p.2‖
          ≤ 1 * ‖φ p.2‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = ‖φ p.2‖ := one_mul _
    have hlhs : ∫ x, (∫ y, U.indicator (fun _ => (1 : ℂ)) (x * y) * φ y ∂μ) ∂μ = (Vtot : ℂ) := by
      simp only [htrans_one, integral_const, Complex.real_smul, mul_one, Measure.real, Vtot]
    have hrhs : ∫ x, (∫ y, U.indicator (fun _ => (1 : ℂ)) (x * y) * φ y ∂μ) ∂μ =
        ((μ U).toReal : ℂ) := by
      rw [integral_integral_swap hprod_int]
      have hinner : ∀ y : Circle,
          (∫ x, U.indicator (fun _ => (1 : ℂ)) (x * y) * φ y ∂μ) = ((μ U).toReal : ℂ) * φ y := by
        intro y
        rw [integral_mul_const]
        congr 1
        have hcomm : (fun x : Circle => U.indicator (fun _ => (1 : ℂ)) (x * y)) =
            (fun x : Circle => U.indicator (fun _ => (1 : ℂ)) (y * x)) :=
          funext fun x => by rw [mul_comm]
        rw [hcomm, integral_mul_left_eq_self (U.indicator (fun _ => (1 : ℂ))) y,
          integral_indicator_const _ hU_open.measurableSet, Complex.real_smul, mul_one,
          Measure.real]
      simp only [hinner, integral_const_mul, hint_φ, mul_one]
    have heq_real : Vtot = (μ U).toReal := by
      have := congrArg Complex.re (hlhs.symm.trans hrhs)
      simpa using this
    linarith
  exact ⟨Circle, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, μ, inferInstance, inferInstance, n,
    hinf_circle, hn_c0, hn_not_l1⟩

/-! ### Section E: Nonzero non-compact constructions (Part 3a and Part 3b) -/

lemma tendsto_quad_phase_avg_zero (m : ℤ) (hm : m ≠ 0) (θ : ℝ) :
    Tendsto (fun N : ℕ => (((N : ℂ) + 1)⁻¹) *
      ∑ k ∈ Finset.range (N + 1),
        Complex.exp (Complex.I * ((2 : ℝ) * (m : ℝ) * (k : ℝ) + θ))) atTop (𝓝 0) := by
  let z : ℂ := Complex.exp (Complex.I * ((2 : ℝ) * (m : ℝ)))
  have hz_norm : ‖z‖ = 1 := by
    have heq : Complex.I * ((2 : ℝ) * (m : ℝ) : ℂ) = (((2 : ℝ) * (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [z, heq, Complex.norm_exp_ofReal_mul_I]
  have hz_ne_one : z ≠ 1 := by
    intro h1
    rw [show (1 : ℂ) = Complex.exp 0 from Complex.exp_zero.symm,
      Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨q, hq⟩ := h1
    have him : (2 : ℝ) * (m : ℝ) = (q : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hq
      simpa [Complex.mul_im] using this
    by_cases hq0 : q = 0
    · rw [hq0] at him
      simp only [Int.cast_zero, zero_mul] at him
      have hm0 : (m : ℝ) = 0 := by linarith
      exact hm (Int.cast_eq_zero.mp hm0)
    · have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq0
      have hpi : Real.pi = (((m : ℚ) / (q : ℚ) : ℚ) : ℝ) := by
        push_cast
        rw [eq_div_iff hqR]
        linarith
      exact irrational_pi.ne_rat ((m : ℚ) / (q : ℚ)) hpi
  have hzm1_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne_one)
  have hbound : ∀ N : ℕ, ‖(((N : ℂ) + 1)⁻¹) *
      ∑ k ∈ Finset.range (N + 1),
        Complex.exp (Complex.I * ((2 : ℝ) * (m : ℝ) * (k : ℝ) + θ))‖ ≤
      (2 / ‖z - 1‖) / ((N : ℝ) + 1) := fun N => by
    have hMpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hnormN : ‖(N : ℂ) + 1‖ = (N : ℝ) + 1 := by
      rw [show (N : ℂ) + 1 = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
    have hfactor : ∑ k ∈ Finset.range (N + 1),
        Complex.exp (Complex.I * ((2 : ℝ) * (m : ℝ) * (k : ℝ) + θ)) =
        Complex.exp (Complex.I * (θ : ℂ)) * ∑ k ∈ Finset.range (N + 1), z ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [hfactor, geom_sum_eq hz_ne_one (N + 1), norm_mul, norm_inv, hnormN, norm_mul, norm_div]
    have hθ_norm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
    have hpow_le : ‖z ^ (N + 1) - 1‖ ≤ 2 := by
      calc ‖z ^ (N + 1) - 1‖ ≤ ‖z ^ (N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ ^ (N + 1) + 1 := by rw [norm_pow, norm_one]
        _ = 2 := by rw [hz_norm, one_pow]; norm_num
    rw [hθ_norm, one_mul]
    calc ((N : ℝ) + 1)⁻¹ * (‖z ^ (N + 1) - 1‖ / ‖z - 1‖)
        ≤ ((N : ℝ) + 1)⁻¹ * (2 / ‖z - 1‖) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow_le hzm1_pos.le)
            (inv_nonneg.mpr hMpos.le)
      _ = (2 / ‖z - 1‖) / ((N : ℝ) + 1) := by ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((2 / ‖z - 1‖) / ε)
  rw [Filter.eventually_atTop]
  refine ⟨N0, fun N hN => ?_⟩
  rw [dist_zero_right]
  have hMpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hlt : 2 / ‖z - 1‖ < (N0 : ℝ) * ε := (div_lt_iff₀ hε).mp hN0
  have hle : (N0 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hlt2 : 2 / ‖z - 1‖ < ε * ((N : ℝ) + 1) := by nlinarith
  exact (hbound N).trans_lt ((div_lt_iff₀ hMpos).mpr hlt2)


/-! #### Part 3a: Discrete non-compact construction on `Multiplicative ℤ` -/

noncomputable def avgZ (N : ℕ) (h : ℤ → ℂ) : ℂ :=
  (((N : ℂ) + 1)⁻¹) * ∑ k ∈ Finset.range (N + 1), h (k : ℤ)

noncomputable def banachLimZ (𝒰 : Ultrafilter ℕ) (h : ℤ → ℂ) : ℂ :=
  uLim 𝒰 (fun N => avgZ N h)

lemma norm_avgZ_le (h : ℤ → ℂ) (C : ℝ) (hC : ∀ z, ‖h z‖ ≤ C) (N : ℕ) :
    ‖avgZ N h‖ ≤ C := by
  have hMpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hnormN : ‖(N : ℂ) + 1‖ = (N : ℝ) + 1 := by
    rw [show (N : ℂ) + 1 = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
  simp only [avgZ, norm_mul, norm_inv, hnormN]
  have hsum : ‖∑ k ∈ Finset.range (N + 1), h (k : ℤ)‖ ≤ ((N : ℝ) + 1) * C := by
    calc ‖∑ k ∈ Finset.range (N + 1), h (k : ℤ)‖
        ≤ ∑ k ∈ Finset.range (N + 1), ‖h (k : ℤ)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (N + 1), C := Finset.sum_le_sum fun k _ => hC _
      _ = ((N : ℝ) + 1) * C := by simp [Nat.cast_add]
  calc ((N : ℝ) + 1)⁻¹ * ‖∑ k ∈ Finset.range (N + 1), h (k : ℤ)‖
      ≤ ((N : ℝ) + 1)⁻¹ * (((N : ℝ) + 1) * C) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hMpos.le)
    _ = C := inv_mul_cancel_left₀ hMpos.ne' C

lemma norm_banachLimZ_le (𝒰 : Ultrafilter ℕ) (h : ℤ → ℂ) (C : ℝ) (hC : ∀ z, ‖h z‖ ≤ C) :
    ‖banachLimZ 𝒰 h‖ ≤ C :=
  norm_uLim_le 𝒰 (norm_avgZ_le h C hC)

lemma banachLimZ_const (𝒰 : Ultrafilter ℕ) (c : ℂ) :
    banachLimZ 𝒰 (fun _ => c) = c := by
  have havg : ∀ N : ℕ, avgZ N (fun _ => c) = c := fun N => by
    have hMne : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    simp only [avgZ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc, inv_mul_cancel₀ hMne, one_mul]
  change uLim 𝒰 (fun N => avgZ N (fun _ => c)) = c
  simp only [havg, uLim_const]

lemma banachLimZ_add (𝒰 : Ultrafilter ℕ) {h1 h2 : ℤ → ℂ}
    (hb1 : ∃ C, ∀ z, ‖h1 z‖ ≤ C) (hb2 : ∃ C, ∀ z, ‖h2 z‖ ≤ C) :
    banachLimZ 𝒰 (fun z => h1 z + h2 z) = banachLimZ 𝒰 h1 + banachLimZ 𝒰 h2 := by
  obtain ⟨C1, hC1⟩ := hb1
  obtain ⟨C2, hC2⟩ := hb2
  have heq : (fun N => avgZ N (fun z => h1 z + h2 z)) = fun N => avgZ N h1 + avgZ N h2 := by
    ext N; simp [avgZ, Finset.sum_add_distrib, mul_add]
  change uLim 𝒰 (fun N => avgZ N (fun z => h1 z + h2 z)) = _
  rw [heq]
  exact uLim_add 𝒰 ⟨C1, norm_avgZ_le h1 C1 hC1⟩ ⟨C2, norm_avgZ_le h2 C2 hC2⟩

lemma banachLimZ_smul (𝒰 : Ultrafilter ℕ) (c : ℂ) {h : ℤ → ℂ} (hb : ∃ C, ∀ z, ‖h z‖ ≤ C) :
    banachLimZ 𝒰 (fun z => c * h z) = c * banachLimZ 𝒰 h := by
  obtain ⟨C, hC⟩ := hb
  have heq : (fun N => avgZ N (fun z => c * h z)) = fun N => c * avgZ N h := by
    ext N; simp only [avgZ, ← Finset.mul_sum]; ring
  change uLim 𝒰 (fun N => avgZ N (fun z => c * h z)) = _
  rw [heq]
  exact uLim_smul 𝒰 c ⟨C, norm_avgZ_le h C hC⟩

lemma banachLimZ_conj (𝒰 : Ultrafilter ℕ) {h : ℤ → ℂ} (hb : ∃ C, ∀ z, ‖h z‖ ≤ C) :
    banachLimZ 𝒰 (fun z => star (h z)) = star (banachLimZ 𝒰 h) := by
  obtain ⟨C, hC⟩ := hb
  have heq : (fun N => avgZ N (fun z => star (h z))) = fun N => star (avgZ N h) := by
    ext N
    have hreal : star (((N : ℂ) + 1)⁻¹) = (((N : ℂ) + 1)⁻¹) := by
      rw [show (((N : ℂ) + 1)⁻¹) = ((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.star_def, Complex.conj_ofReal]
    simp only [avgZ, star_mul', star_sum, hreal]
  change uLim 𝒰 (fun N => avgZ N (fun z => star (h z))) = _
  rw [heq]
  exact uLim_conj 𝒰 ⟨C, norm_avgZ_le h C hC⟩

lemma banachLimZ_nonneg (𝒰 : Ultrafilter ℕ) {h : ℤ → ℂ} (hb : ∃ C, ∀ z, ‖h z‖ ≤ C)
    (hpos : ∀ z, 0 ≤ (h z).re ∧ (h z).im = 0) :
    0 ≤ (banachLimZ 𝒰 h).re ∧ (banachLimZ 𝒰 h).im = 0 := by
  obtain ⟨C, hC⟩ := hb
  refine uLim_nonneg 𝒰 ⟨C, norm_avgZ_le h C hC⟩ fun N => ?_
  have hMpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hinv : (((N : ℂ) + 1)⁻¹) = ((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  simp only [avgZ, hinv, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, Complex.re_sum, Complex.im_sum]
  refine ⟨mul_nonneg (inv_nonneg.mpr hMpos.le) (Finset.sum_nonneg fun k _ => (hpos _).1), ?_⟩
  rw [Finset.sum_eq_zero fun k _ => (hpos _).2, mul_zero]

lemma banachLimZ_sum (𝒰 : Ultrafilter ℕ) {ι : Type*} (s : Finset ι) (H : ι → ℤ → ℂ)
    (hH : ∀ i ∈ s, ∃ C, ∀ z, ‖H i z‖ ≤ C) :
    banachLimZ 𝒰 (fun z => ∑ i ∈ s, H i z) = ∑ i ∈ s, banachLimZ 𝒰 (H i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact banachLimZ_const 𝒰 0
  | @insert a s ha ih =>
    have hH1 : ∃ C, ∀ z, ‖H a z‖ ≤ C := hH a (Finset.mem_insert_self a s)
    have hH2 : ∃ C, ∀ z, ‖∑ i ∈ s, H i z‖ ≤ C := by
      choose Ci hCi using fun i : s => hH i.1 (Finset.mem_insert_of_mem i.2)
      refine ⟨∑ i : s, Ci i, fun z => ?_⟩
      calc ‖∑ i ∈ s, H i z‖ ≤ ∑ i ∈ s, ‖H i z‖ := norm_sum_le _ _
        _ = ∑ i : s, ‖H i.1 z‖ := (Finset.sum_coe_sort s fun i => ‖H i z‖).symm
        _ ≤ ∑ i : s, Ci i := Finset.sum_le_sum fun i _ => hCi i z
    have heq : (fun z => ∑ i ∈ insert a s, H i z) = fun z => H a z + ∑ i ∈ s, H i z := by
      ext z; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha, banachLimZ_add 𝒰 hH1 hH2,
      ih (fun i hi => hH i (Finset.mem_insert_of_mem hi))]

lemma banachLimZ_shift_one (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (h : ℤ → ℂ) (C : ℝ) (hC : ∀ z, ‖h z‖ ≤ C) :
    banachLimZ 𝒰 (fun z => h (z + 1)) = banachLimZ 𝒰 h := by
  apply sub_eq_zero.mp
  have hdiff : ∀ N : ℕ, avgZ N (fun z => h (z + 1)) - avgZ N h =
      (((N : ℂ) + 1)⁻¹) * (h ((N + 1 : ℕ) : ℤ) - h 0) := fun N => by
    simp only [avgZ, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    have h1 : ∀ k : ℕ, h ((k : ℤ) + 1) = h ((k + 1 : ℕ) : ℤ) := fun k => by push_cast; rfl
    simp only [h1]
    exact Finset.sum_range_sub (fun k : ℕ => h (k : ℤ)) (N + 1)
  have ht0 : Tendsto (fun N => avgZ N (fun z => h (z + 1)) - avgZ N h) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * max C 0 / ε)
    rw [Filter.eventually_atTop]
    refine ⟨N0, fun N hN => ?_⟩
    rw [dist_zero_right, hdiff N, norm_mul, norm_inv]
    have hMpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hnormN : ‖(N : ℂ) + 1‖ = (N : ℝ) + 1 := by
      rw [show (N : ℂ) + 1 = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
    rw [hnormN]
    have h2 : ‖h ((N + 1 : ℕ) : ℤ) - h 0‖ ≤ 2 * max C 0 := by
      calc ‖h ((N + 1 : ℕ) : ℤ) - h 0‖ ≤ ‖h ((N + 1 : ℕ) : ℤ)‖ + ‖h 0‖ := norm_sub_le _ _
        _ ≤ max C 0 + max C 0 :=
            add_le_add ((hC _).trans (le_max_left _ _)) ((hC _).trans (le_max_left _ _))
        _ = 2 * max C 0 := by ring
    have hlt : 2 * max C 0 < (N0 : ℝ) * ε := (div_lt_iff₀ hε).mp hN0
    have hle : (N0 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    have hlt2 : 2 * max C 0 < ε * ((N : ℝ) + 1) := by nlinarith
    calc ((N : ℝ) + 1)⁻¹ * ‖h ((N + 1 : ℕ) : ℤ) - h 0‖
        ≤ ((N : ℝ) + 1)⁻¹ * (2 * max C 0) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hMpos.le)
      _ = (2 * max C 0) / ((N : ℝ) + 1) := by ring
      _ < ε := (div_lt_iff₀ hMpos).mpr hlt2
  have hsub_uLim : banachLimZ 𝒰 (fun z => h (z + 1)) - banachLimZ 𝒰 h =
      uLim 𝒰 (fun N => avgZ N (fun z => h (z + 1)) - avgZ N h) := by
    have ha : ∃ C', ∀ N, ‖avgZ N (fun z => h (z + 1))‖ ≤ C' :=
      ⟨C, norm_avgZ_le (fun z => h (z + 1)) C (fun _ => hC _)⟩
    have hb : ∃ C', ∀ N, ‖avgZ N h‖ ≤ C' := ⟨C, norm_avgZ_le h C hC⟩
    have hneg := uLim_smul 𝒰 (-1 : ℂ) hb
    have hadd := uLim_add 𝒰 (b := fun N => -avgZ N h) ha
      ⟨C, fun N => by simpa using norm_avgZ_le h C hC N⟩
    change uLim 𝒰 _ - uLim 𝒰 _ = _
    rw [sub_eq_add_neg, show -uLim 𝒰 (fun N => avgZ N h) = uLim 𝒰 (fun N => -avgZ N h) by
      simpa using hneg.symm, ← hadd]
    rfl
  rw [hsub_uLim]
  exact uLim_eq_of_tendsto 𝒰 (ht0.mono_left h𝒰)

lemma banachLimZ_shift (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (a : ℤ) (h : ℤ → ℂ) (C : ℝ) (hC : ∀ z, ‖h z‖ ≤ C) :
    banachLimZ 𝒰 (fun z => h (z + a)) = banachLimZ 𝒰 h := by
  induction a using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have heq : (fun z : ℤ => h (z + ((k : ℤ) + 1))) = fun z => h ((z + 1) + (k : ℤ)) := by
      ext z; congr 1; ring
    rw [heq, banachLimZ_shift_one 𝒰 h𝒰 (fun z => h (z + (k : ℤ))) C (fun _ => hC _), ih]
  | pred k ih =>
    have h1 := banachLimZ_shift_one 𝒰 h𝒰 (fun z => h (z + (-(k : ℤ) - 1))) C (fun _ => hC _)
    have heq : (fun z : ℤ => h (z + 1 + (-(k : ℤ) - 1))) = fun z => h (z + -(k : ℤ)) := by
      ext z; congr 1; ring
    rw [heq, ih] at h1
    exact h1.symm

noncomputable def ec (m : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((m : ℝ) ^ 2))

lemma norm_ec (m : ℤ) : ‖ec m‖ = 1 := by
  have heq : Complex.I * ((m : ℝ) : ℂ) ^ 2 = (((m : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  simp only [ec]
  rw [heq, Complex.norm_exp_ofReal_mul_I]

lemma ec_prod_tendsto (a b : ℤ) (hab : a ≠ b) :
    Tendsto (fun N : ℕ => (((N : ℂ) + 1)⁻¹) *
      ∑ k ∈ Finset.range (N + 1), star (ec ((k : ℤ) + a)) * ec ((k : ℤ) + b)) atTop (𝓝 0) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  set θ : ℝ := (b : ℝ) ^ 2 - (a : ℝ) ^ 2
  have heq : ∀ k : ℕ, star (ec ((k : ℤ) + a)) * ec ((k : ℤ) + b) =
      Complex.exp (Complex.I * ((2 : ℝ) * ((b - a : ℤ) : ℝ) * (k : ℝ) + θ)) := fun k => by
    simp only [ec, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_I, map_pow, Complex.conj_ofReal, θ]
    push_cast; ring
  have hfun : (fun N : ℕ => (((N : ℂ) + 1)⁻¹) *
      ∑ k ∈ Finset.range (N + 1), star (ec ((k : ℤ) + a)) * ec ((k : ℤ) + b)) =
      fun N : ℕ => (((N : ℂ) + 1)⁻¹) *
        ∑ k ∈ Finset.range (N + 1),
          Complex.exp (Complex.I * ((2 : ℝ) * ((b - a : ℤ) : ℝ) * (k : ℝ) + θ)) := by
    ext N; congr 1; exact Finset.sum_congr rfl fun k _ => heq k
  rw [hfun]
  exact tendsto_quad_phase_avg_zero (b - a) hba θ

lemma chirpZ_ortho (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (a b : ℤ) :
    banachLimZ 𝒰 (fun k => ec (k - a) * star (ec (k - b))) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    have heq : (fun k : ℤ => ec (k - a) * star (ec (k - a))) = fun _ => (1 : ℂ) := by
      ext k; rw [Complex.star_def, Complex.mul_conj', norm_ec]; norm_num
    rw [heq, banachLimZ_const, if_pos rfl]
  · simp only [if_neg hab]
    have heq : (fun k : ℤ => ec (k - a) * star (ec (k - b))) =
        fun k => star (ec (k + (-b))) * ec (k + (-a)) := by
      ext k; simp only [sub_eq_add_neg, mul_comm]
    rw [heq]
    have hne : (-b : ℤ) ≠ -a := fun h => hab (neg_inj.mp h).symm
    exact uLim_eq_of_tendsto 𝒰 ((ec_prod_tendsto (-b) (-a) hne).mono_left h𝒰)

lemma chirpZ_bessel (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (f : ℤ → ℂ) (M : ℝ) (_hM : 0 ≤ M) (hf : ∀ k, ‖f k‖ ≤ M) (F : Finset ℤ) :
    ∑ a ∈ F, ‖banachLimZ 𝒰 (fun k => ec (k - a) * f k)‖ ^ 2 ≤ M ^ 2 := by
  classical
  let c (a : ℤ) : ℂ := banachLimZ 𝒰 (fun k => ec (k - a) * f k)
  let w (k : ℤ) : ℂ := f k - ∑ a ∈ F, c a * star (ec (k - a))
  set Cw : ℝ := M + ∑ a ∈ F, ‖c a‖
  have hCw : ∀ k, ‖w k‖ ≤ Cw := fun k => by
    calc ‖w k‖ ≤ ‖f k‖ + ‖∑ a ∈ F, c a * star (ec (k - a))‖ := norm_sub_le _ _
      _ ≤ M + ∑ a ∈ F, ‖c a * star (ec (k - a))‖ := add_le_add (hf k) (norm_sum_le _ _)
      _ = Cw := by
          simp only [Cw]; congr 1
          refine Finset.sum_congr rfl fun a _ => by rw [norm_mul, norm_star, norm_ec, mul_one]
  have hpos : 0 ≤ (banachLimZ 𝒰 (fun k => star (w k) * w k)).re := by
    refine (banachLimZ_nonneg 𝒰 ⟨Cw ^ 2, fun k => ?_⟩ fun k => ?_).1
    · rw [norm_mul, norm_star, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hCw k) 2
    · rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨sq_nonneg _, rfl⟩
  have hexpand : ∀ k : ℤ, star (w k) * w k =
      star (f k) * f k +
      (∑ a ∈ F, (-c a) * (star (f k) * star (ec (k - a)))) +
      (∑ a ∈ F, (-star (c a)) * (ec (k - a) * f k)) +
      (∑ a ∈ F, ∑ b ∈ F, (star (c a) * c b) * (ec (k - a) * star (ec (k - b)))) := fun k => by
    set S : ℂ := ∑ a ∈ F, c a * star (ec (k - a))
    have hw_eq : star (w k) * w k =
        star (f k) * f k - star (f k) * S - star S * f k + star S * S := by
      simp only [w, S, star_sub]; ring
    have hS1 : -star (f k) * S = ∑ a ∈ F, (-c a) * (star (f k) * star (ec (k - a))) := by
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hS2 : -star S * f k = ∑ a ∈ F, (-star (c a)) * (ec (k - a) * f k) := by
      simp only [S, star_sum, star_mul', star_star, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hS3 : star S * S =
        ∑ a ∈ F, ∑ b ∈ F, (star (c a) * c b) * (ec (k - a) * star (ec (k - b))) := by
      simp only [S, star_sum, star_mul', star_star]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
    rw [hw_eq, ← hS3, show star (f k) * f k - star (f k) * S - star S * f k + star S * S =
      star (f k) * f k + (-star (f k) * S) + (-star S * f k) + star S * S by ring, hS1, hS2]
  have hbf : ∃ C, ∀ k, ‖star (f k) * f k‖ ≤ C := ⟨M ^ 2, fun k => by
    rw [norm_mul, norm_star, ← sq]; exact pow_le_pow_left₀ (norm_nonneg _) (hf k) 2⟩
  have hb1 : ∀ a ∈ F, ∃ C, ∀ k, ‖(-c a) * (star (f k) * star (ec (k - a)))‖ ≤ C := fun a _ =>
    ⟨‖c a‖ * M, fun k => by
      rw [norm_mul, norm_neg, norm_mul, norm_star, norm_star, norm_ec, mul_one]
      exact mul_le_mul_of_nonneg_left (hf k) (norm_nonneg _)⟩
  have hb2 : ∀ a ∈ F, ∃ C, ∀ k, ‖(-star (c a)) * (ec (k - a) * f k)‖ ≤ C := fun a _ =>
    ⟨‖c a‖ * M, fun k => by
      rw [norm_mul, norm_neg, norm_star, norm_mul, norm_ec, one_mul]
      exact mul_le_mul_of_nonneg_left (hf k) (norm_nonneg _)⟩
  have hb3 : ∀ a ∈ F, ∀ b ∈ F, ∃ C, ∀ k,
      ‖(star (c a) * c b) * (ec (k - a) * star (ec (k - b)))‖ ≤ C :=
    fun a _ b _ => ⟨‖c a‖ * ‖c b‖, fun k => by
      rw [norm_mul, norm_mul, norm_star, norm_mul, norm_ec, norm_star, norm_ec, mul_one, mul_one]⟩
  have hS1 : ∃ C, ∀ k, ‖∑ a ∈ F, (-c a) * (star (f k) * star (ec (k - a)))‖ ≤ C :=
    ⟨∑ a ∈ F, ‖c a‖ * M, fun k => (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => by
      rw [norm_mul, norm_neg, norm_mul, norm_star, norm_star, norm_ec, mul_one]
      exact mul_le_mul_of_nonneg_left (hf k) (norm_nonneg _))⟩
  have hS2 : ∃ C, ∀ k, ‖∑ a ∈ F, (-star (c a)) * (ec (k - a) * f k)‖ ≤ C :=
    ⟨∑ a ∈ F, ‖c a‖ * M, fun k => (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => by
      rw [norm_mul, norm_neg, norm_star, norm_mul, norm_ec, one_mul]
      exact mul_le_mul_of_nonneg_left (hf k) (norm_nonneg _))⟩
  have hS3 : ∃ C, ∀ k,
      ‖∑ a ∈ F, ∑ b ∈ F, (star (c a) * c b) * (ec (k - a) * star (ec (k - b)))‖ ≤ C :=
    ⟨∑ a ∈ F, ∑ b ∈ F, ‖c a‖ * ‖c b‖, fun k => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
        rw [norm_mul, norm_mul, norm_star, norm_mul, norm_ec, norm_star, norm_ec,
          mul_one, mul_one]))⟩
  have hS3_row : ∀ a ∈ F, ∃ C, ∀ k,
      ‖∑ b ∈ F, (star (c a) * c b) * (ec (k - a) * star (ec (k - b)))‖ ≤ C :=
    fun a _ => ⟨∑ b ∈ F, ‖c a‖ * ‖c b‖, fun k => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun b _ => by
        rw [norm_mul, norm_mul, norm_star, norm_mul, norm_ec, norm_star, norm_ec,
          mul_one, mul_one])⟩
  have hval : banachLimZ 𝒰 (fun k => star (w k) * w k) =
      banachLimZ 𝒰 (fun k => star (f k) * f k) - ∑ a ∈ F, ((‖c a‖ ^ 2 : ℝ) : ℂ) := by
    rw [show (fun k => star (w k) * w k) = _ from funext hexpand]
    obtain ⟨C1, hC1⟩ := hbf
    obtain ⟨C2, hC2⟩ := hS1
    obtain ⟨C3, hC3⟩ := hS2
    rw [banachLimZ_add 𝒰 ⟨C1 + C2 + C3, fun k => by
        calc ‖star (f k) * f k + _ + _‖ ≤ ‖star (f k) * f k + _‖ + ‖_‖ := norm_add_le _ _
          _ ≤ (C1 + C2) + C3 := add_le_add
              ((norm_add_le _ _).trans (add_le_add (hC1 k) (hC2 k))) (hC3 k)⟩ hS3,
      banachLimZ_add 𝒰 ⟨C1 + C2, fun k => (norm_add_le _ _).trans (add_le_add (hC1 k) (hC2 k))⟩
        ⟨C3, hC3⟩,
      banachLimZ_add 𝒰 ⟨C1, hC1⟩ ⟨C2, hC2⟩,
      banachLimZ_sum 𝒰 F _ hb1, banachLimZ_sum 𝒰 F _ hb2, banachLimZ_sum 𝒰 F _ hS3_row]
    have ht1 : ∑ a ∈ F, banachLimZ 𝒰 (fun k => (-c a) * (star (f k) * star (ec (k - a)))) =
        -∑ a ∈ F, ((‖c a‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [banachLimZ_smul 𝒰 (-c a) ⟨M, fun k => by
        rw [norm_mul, norm_star, norm_star, norm_ec, mul_one]; exact hf k⟩]
      have hst : banachLimZ 𝒰 (fun k => star (f k) * star (ec (k - a))) = star (c a) := by
        have : (fun k => star (f k) * star (ec (k - a))) = fun k => star (ec (k - a) * f k) := by
          ext k; rw [star_mul]
        rw [this, banachLimZ_conj 𝒰 ⟨M, fun k => by rw [norm_mul, norm_ec, one_mul]; exact hf k⟩]
      rw [hst, neg_mul, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have ht2 : ∑ a ∈ F, banachLimZ 𝒰 (fun k => (-star (c a)) * (ec (k - a) * f k)) =
        -∑ a ∈ F, ((‖c a‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [banachLimZ_smul 𝒰 (-star (c a)) ⟨M, fun k => by
        rw [norm_mul, norm_ec, one_mul]; exact hf k⟩, neg_mul, Complex.star_def, Complex.conj_mul',
        Complex.ofReal_pow]
    have ht3 : ∑ a ∈ F, banachLimZ 𝒰 (fun k => ∑ b ∈ F,
          (star (c a) * c b) * (ec (k - a) * star (ec (k - b)))) =
        ∑ a ∈ F, ((‖c a‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [banachLimZ_sum 𝒰 F _ (hb3 a ha)]
      have hterm : ∀ b ∈ F, banachLimZ 𝒰 (fun k =>
          (star (c a) * c b) * (ec (k - a) * star (ec (k - b)))) =
          if a = b then ((‖c a‖ ^ 2 : ℝ) : ℂ) else 0 := fun b _ => by
        rw [banachLimZ_smul 𝒰 _ ⟨1, fun k => by
          rw [norm_mul, norm_ec, norm_star, norm_ec, mul_one]⟩, chirpZ_ortho 𝒰 h𝒰 a b]
        split_ifs with hab
        · subst hab; rw [mul_one, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq F a, if_pos ha]
    rw [ht1, ht2, ht3]; ring
  rw [hval, Complex.sub_re, Complex.re_sum] at hpos
  simp only [Complex.ofReal_re] at hpos
  have hff : (banachLimZ 𝒰 (fun k => star (f k) * f k)).re ≤ M ^ 2 :=
    (Complex.re_le_norm _).trans (norm_banachLimZ_le 𝒰 _ (M ^ 2) fun k => by
      rw [norm_mul, norm_star, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf k) 2)
  linarith

lemma part3a_discrete_Z :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (μ : Measure G) (_ : μ.IsHaarMeasure) (_ : μ.Regular)
      (n : StrongDual ℂ (Lp ℂ ⊤ μ)),
        DiscreteTopology G ∧ ¬ CompactSpace G ∧ n ≠ 0 ∧ HasC0Orbit μ n := by
  classical
  let : TopologicalSpace (Multiplicative ℤ) := ⊥
  let : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  let : IsTopologicalGroup (Multiplicative ℤ) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let : MeasurableSpace (Multiplicative ℤ) := borel (Multiplicative ℤ)
  let : BorelSpace (Multiplicative ℤ) := ⟨rfl⟩
  let μ : Measure (Multiplicative ℤ) := Measure.haar
  have hnc : ¬ CompactSpace (Multiplicative ℤ) := by
    intro hcomp
    have hfin : (Set.univ : Set (Multiplicative ℤ)).Finite := isCompact_univ.finite_of_discrete
    have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
    exact Set.infinite_univ hfin
  have hae_forall : ∀ {P : Multiplicative ℤ → Prop}, (∀ᵐ y ∂μ, P y) → ∀ y, P y := by
    intro P h y
    by_contra hy
    have hle : μ {y} ≤ μ {z | ¬ P z} := measure_mono (Set.singleton_subset_iff.mpr hy)
    have h0 : μ {z | ¬ P z} = 0 := h
    rw [h0] at hle
    exact ((isOpen_discrete {y}).measure_pos μ ⟨y, rfl⟩).not_ge hle
  obtain ⟨𝒰, h𝒰⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  let L : Lp ℂ ⊤ μ →ₗ[ℂ] ℂ :=
    { toFun := fun f =>
        banachLimZ 𝒰 (fun k => ec k * (f : Multiplicative ℤ → ℂ) (Multiplicative.ofAdd k))
      map_add' := fun f1 f2 => by
        have h1 : (fun k : ℤ => ec k * (f1 + f2 : Lp ℂ ⊤ μ) (Multiplicative.ofAdd k)) =
            fun k => ec k * (f1 : Multiplicative ℤ → ℂ) (Multiplicative.ofAdd k) +
              ec k * (f2 : Multiplicative ℤ → ℂ) (Multiplicative.ofAdd k) := by
          ext k
          rw [hae_forall (Lp.coeFn_add f1 f2) (Multiplicative.ofAdd k), Pi.add_apply, mul_add]
        rw [h1]
        exact banachLimZ_add 𝒰
          ⟨‖f1‖, fun k => by
            rw [norm_mul, norm_ec, one_mul]; exact hae_forall (ae_norm_le_lp_norm f1) _⟩
          ⟨‖f2‖, fun k => by
            rw [norm_mul, norm_ec, one_mul]; exact hae_forall (ae_norm_le_lp_norm f2) _⟩
      map_smul' := fun c f => by
        have h1 : (fun k : ℤ => ec k * (c • f : Lp ℂ ⊤ μ) (Multiplicative.ofAdd k)) =
            fun k => c * (ec k * (f : Multiplicative ℤ → ℂ) (Multiplicative.ofAdd k)) := by
          ext k
          rw [hae_forall (Lp.coeFn_smul c f) (Multiplicative.ofAdd k), Pi.smul_apply, smul_eq_mul]
          ring
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [h1]
        exact banachLimZ_smul 𝒰 c
          ⟨‖f‖, fun k => by
            rw [norm_mul, norm_ec, one_mul]; exact hae_forall (ae_norm_le_lp_norm f) _⟩ }
  let n : StrongDual ℂ (Lp ℂ ⊤ μ) :=
    L.mkContinuous 1 (fun f => by
      change ‖banachLimZ 𝒰 (fun k =>
        ec k * (f : Multiplicative ℤ → ℂ) (Multiplicative.ofAdd k))‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact norm_banachLimZ_le 𝒰 _ ‖f‖ fun k => by
        rw [norm_mul, norm_ec, one_mul]; exact hae_forall (ae_norm_le_lp_norm f) _)
  have hn_ne : n ≠ 0 := by
    intro h0
    have hmem : MemLp (fun z : Multiplicative ℤ => star (ec (Multiplicative.toAdd z))) ⊤ μ :=
      memLp_top_of_bound (continuous_of_discreteTopology (f := fun z : Multiplicative ℤ =>
        star (ec (Multiplicative.toAdd z)))).aestronglyMeasurable 1
        (Eventually.of_forall fun z => by
        rw [Complex.star_def, Complex.norm_conj, norm_ec])
    let f0 : Lp ℂ ⊤ μ := hmem.toLp _
    have hnf0 : n f0 = 1 := by
      change banachLimZ 𝒰 (fun k => ec k * (f0 : Multiplicative ℤ → ℂ) (Multiplicative.ofAdd k)) = 1
      have heq : (fun k : ℤ => ec k * (f0 : Multiplicative ℤ → ℂ) (Multiplicative.ofAdd k)) =
          fun _ => (1 : ℂ) := by
        ext k
        rw [hae_forall hmem.coeFn_toLp (Multiplicative.ofAdd k)]
        dsimp only
        rw [toAdd_ofAdd, Complex.star_def, Complex.mul_conj', norm_ec]
        norm_num
      rw [heq, banachLimZ_const]
    rw [h0] at hnf0
    exact zero_ne_one hnf0
  have hpsi_eq : ∀ (f : Lp ℂ ⊤ μ) (x : Multiplicative ℤ),
      psi μ n f x = banachLimZ 𝒰 (fun k => ec (k - Multiplicative.toAdd x) *
        (f : Multiplicative ℤ → ℂ) (Multiplicative.ofAdd k)) := fun f x => by
    change banachLimZ 𝒰 (fun k => ec k * (leftTranslateLinf μ x f : Multiplicative ℤ → ℂ)
      (Multiplicative.ofAdd k)) = _
    have h1 : (fun k : ℤ => ec k * (leftTranslateLinf μ x f : Multiplicative ℤ → ℂ)
        (Multiplicative.ofAdd k)) =
        fun k => ec k * (f : Multiplicative ℤ → ℂ)
          (Multiplicative.ofAdd (k + Multiplicative.toAdd x)) := by
      ext k
      rw [hae_forall (coeFn_leftTranslateLinf μ x f) (Multiplicative.ofAdd k)]
      congr 2
      rw [ofAdd_add, ofAdd_toAdd, mul_comm]
    rw [h1]
    have hsh := banachLimZ_shift 𝒰 h𝒰 (-Multiplicative.toAdd x)
      (fun k => ec k * (f : Multiplicative ℤ → ℂ)
        (Multiplicative.ofAdd (k + Multiplicative.toAdd x)))
      ‖f‖ (fun k => by rw [norm_mul, norm_ec, one_mul]; exact hae_forall (ae_norm_le_lp_norm f) _)
    rw [← hsh]
    congr 1; ext k; simp [sub_eq_add_neg, add_assoc]
  have hn_c0 : HasC0Orbit μ n := fun f => by
    refine ⟨continuous_of_discreteTopology, ?_⟩
    rw [cocompact_eq_cofinite, Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_cofinite]
    have hsub : {x : Multiplicative ℤ | ¬ dist (psi μ n f x) 0 < ε} ⊆
        {x : Multiplicative ℤ | ε ≤ ‖psi μ n f x‖} := by
      intro x hx; rw [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hx; exact hx
    refine Set.Finite.subset ?_ hsub
    by_contra hinf
    have hinf' : {x : Multiplicative ℤ | ε ≤ ‖psi μ n f x‖}.Infinite := hinf
    obtain ⟨N, hN⟩ := exists_nat_gt (‖f‖ ^ 2 / ε ^ 2)
    obtain ⟨F, hFsub, hFcard⟩ := hinf'.exists_subset_card_eq N
    let FZ : Finset ℤ := F.image Multiplicative.toAdd
    have hFZ_card : FZ.card = N := by
      rw [Finset.card_image_of_injective F Multiplicative.toAdd.injective, hFcard]
    have h1 : (N : ℝ) * ε ^ 2 ≤ ∑ a ∈ FZ, ‖banachLimZ 𝒰 (fun k => ec (k - a) *
        (f : Multiplicative ℤ → ℂ) (Multiplicative.ofAdd k))‖ ^ 2 := by
      calc (N : ℝ) * ε ^ 2 = ∑ _a ∈ FZ, ε ^ 2 := by simp [hFZ_card]
        _ ≤ ∑ a ∈ FZ, ‖banachLimZ 𝒰 (fun k => ec (k - a) *
              (f : Multiplicative ℤ → ℂ) (Multiplicative.ofAdd k))‖ ^ 2 := by
            refine Finset.sum_le_sum fun a ha => ?_
            obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp ha
            rw [← hpsi_eq f x]
            exact pow_le_pow_left₀ hε.le (hFsub hxF) 2
    have h2 := chirpZ_bessel 𝒰 h𝒰 (fun k => (f : Multiplicative ℤ → ℂ) (Multiplicative.ofAdd k))
      ‖f‖ (norm_nonneg _) (fun k => hae_forall (ae_norm_le_lp_norm f) _) FZ
    have hlt : ‖f‖ ^ 2 < (N : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN
    linarith
  exact ⟨Multiplicative ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    inferInstance, inferInstance, μ, inferInstance, inferInstance, n,
    inferInstance, hnc, hn_ne, hn_c0⟩

/-! #### Part 3b: Connected non-compact construction on `Multiplicative ℝ` -/

noncomputable def avgR (N : ℕ) (h : ℝ → ℂ) : ℂ :=
  (((N : ℂ) + 1)⁻¹) * ∫ t in Set.Icc (0 : ℝ) ((N : ℝ) + 1), h t ∂volume

noncomputable def banachLimR (𝒰 : Ultrafilter ℕ) (h : ℝ → ℂ) : ℂ :=
  uLim 𝒰 (fun N => avgR N h)

lemma integrableOn_Icc_of_ae_bound {h : ℝ → ℂ} {C : ℝ}
    (hm : AEStronglyMeasurable h volume) (hC : ∀ᵐ t ∂volume, ‖h t‖ ≤ C) (a b : ℝ) :
    IntegrableOn h (Set.Icc a b) volume :=
  (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (C := C)).mono'
    hm.restrict (ae_restrict_of_ae hC)

lemma norm_avgR_le {h : ℝ → ℂ} {C : ℝ} (_hC0 : 0 ≤ C)
    (hm : AEStronglyMeasurable h volume) (hC : ∀ᵐ t ∂volume, ‖h t‖ ≤ C) (N : ℕ) :
    ‖avgR N h‖ ≤ C := by
  have hMpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hnormN : ‖(N : ℂ) + 1‖ = (N : ℝ) + 1 := by
    rw [show (N : ℂ) + 1 = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
  simp only [avgR, norm_mul, norm_inv, hnormN]
  have hvol : (volume (Set.Icc (0 : ℝ) ((N : ℝ) + 1))).toReal = (N : ℝ) + 1 := by
    rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hMpos.le]
  have hint : ‖∫ t in Set.Icc (0 : ℝ) ((N : ℝ) + 1), h t ∂volume‖ ≤ ((N : ℝ) + 1) * C := by
    calc ‖∫ t in Set.Icc (0 : ℝ) ((N : ℝ) + 1), h t ∂volume‖
        ≤ ∫ t in Set.Icc (0 : ℝ) ((N : ℝ) + 1), ‖h t‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ _t in Set.Icc (0 : ℝ) ((N : ℝ) + 1), C ∂volume :=
        setIntegral_mono_ae_restrict (integrableOn_Icc_of_ae_bound hm hC 0 ((N : ℝ) + 1)).norm
          (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
          (ae_restrict_of_ae hC)
      _ = ((N : ℝ) + 1) * C := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]
  calc ((N : ℝ) + 1)⁻¹ * ‖∫ t in Set.Icc (0 : ℝ) ((N : ℝ) + 1), h t ∂volume‖
      ≤ ((N : ℝ) + 1)⁻¹ * (((N : ℝ) + 1) * C) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hMpos.le)
    _ = C := inv_mul_cancel_left₀ hMpos.ne' C

lemma norm_banachLimR_le (𝒰 : Ultrafilter ℕ) {h : ℝ → ℂ} {C : ℝ} (hC0 : 0 ≤ C)
    (hm : AEStronglyMeasurable h volume) (hC : ∀ᵐ t ∂volume, ‖h t‖ ≤ C) :
    ‖banachLimR 𝒰 h‖ ≤ C :=
  norm_uLim_le 𝒰 (norm_avgR_le hC0 hm hC)

lemma banachLimR_congr_ae (𝒰 : Ultrafilter ℕ) {h1 h2 : ℝ → ℂ} (hae : h1 =ᵐ[volume] h2) :
    banachLimR 𝒰 h1 = banachLimR 𝒰 h2 := by
  have heq : (fun N => avgR N h1) = fun N => avgR N h2 := by
    ext N; simp only [avgR]; congr 1
    exact setIntegral_congr_ae measurableSet_Icc (hae.mono fun _ ht _ => ht)
  change uLim 𝒰 (fun N => avgR N h1) = uLim 𝒰 (fun N => avgR N h2)
  rw [heq]

lemma banachLimR_add (𝒰 : Ultrafilter ℕ) {h1 h2 : ℝ → ℂ} {C1 C2 : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2)
    (hm1 : AEStronglyMeasurable h1 volume) (hm2 : AEStronglyMeasurable h2 volume)
    (hC1 : ∀ᵐ t ∂volume, ‖h1 t‖ ≤ C1) (hC2 : ∀ᵐ t ∂volume, ‖h2 t‖ ≤ C2) :
    banachLimR 𝒰 (fun t => h1 t + h2 t) = banachLimR 𝒰 h1 + banachLimR 𝒰 h2 := by
  have heq : (fun N => avgR N (fun t => h1 t + h2 t)) = fun N => avgR N h1 + avgR N h2 := by
    ext N; simp only [avgR, ← mul_add]; congr 1
    exact integral_add (integrableOn_Icc_of_ae_bound hm1 hC1 0 _)
      (integrableOn_Icc_of_ae_bound hm2 hC2 0 _)
  change uLim 𝒰 (fun N => avgR N (fun t => h1 t + h2 t)) = _
  rw [heq]
  exact uLim_add 𝒰 ⟨C1, norm_avgR_le hC10 hm1 hC1⟩ ⟨C2, norm_avgR_le hC20 hm2 hC2⟩

lemma banachLimR_smul (𝒰 : Ultrafilter ℕ) (c : ℂ) {h : ℝ → ℂ} {C : ℝ} (hC0 : 0 ≤ C)
    (hm : AEStronglyMeasurable h volume) (hC : ∀ᵐ t ∂volume, ‖h t‖ ≤ C) :
    banachLimR 𝒰 (fun t => c * h t) = c * banachLimR 𝒰 h := by
  have heq : (fun N => avgR N (fun t => c * h t)) = fun N => c * avgR N h := by
    ext N; simp only [avgR, integral_const_mul]; ring
  change uLim 𝒰 (fun N => avgR N (fun t => c * h t)) = _
  rw [heq]
  exact uLim_smul 𝒰 c ⟨C, norm_avgR_le hC0 hm hC⟩

lemma banachLimR_conj (𝒰 : Ultrafilter ℕ) {h : ℝ → ℂ} {C : ℝ} (hC0 : 0 ≤ C)
    (hm : AEStronglyMeasurable h volume) (hC : ∀ᵐ t ∂volume, ‖h t‖ ≤ C) :
    banachLimR 𝒰 (fun t => star (h t)) = star (banachLimR 𝒰 h) := by
  have heq : (fun N => avgR N (fun t => star (h t))) = fun N => star (avgR N h) := by
    ext N
    have hreal : star (((N : ℂ) + 1)⁻¹) = (((N : ℂ) + 1)⁻¹) := by
      rw [show (((N : ℂ) + 1)⁻¹) = ((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.star_def, Complex.conj_ofReal]
    have hconj : ∫ t in Set.Icc (0 : ℝ) ((N : ℝ) + 1), star (h t) ∂volume =
        star (∫ t in Set.Icc (0 : ℝ) ((N : ℝ) + 1), h t ∂volume) := by
      simp only [Complex.star_def]; exact integral_conj
    simp only [avgR, star_mul', hreal, hconj]
  change uLim 𝒰 (fun N => avgR N (fun t => star (h t))) = _
  rw [heq]
  exact uLim_conj 𝒰 ⟨C, norm_avgR_le hC0 hm hC⟩

lemma banachLimR_nonneg (𝒰 : Ultrafilter ℕ) {h : ℝ → ℂ} {C : ℝ} (hC0 : 0 ≤ C)
    (hm : AEStronglyMeasurable h volume) (hC : ∀ᵐ t ∂volume, ‖h t‖ ≤ C)
    (hpos : ∀ᵐ t ∂volume, 0 ≤ (h t).re ∧ (h t).im = 0) :
    0 ≤ (banachLimR 𝒰 h).re ∧ (banachLimR 𝒰 h).im = 0 := by
  refine uLim_nonneg 𝒰 ⟨C, norm_avgR_le hC0 hm hC⟩ fun N => ?_
  have hMpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hinv : (((N : ℂ) + 1)⁻¹) = ((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hint := integrableOn_Icc_of_ae_bound hm hC 0 ((N : ℝ) + 1)
  have hre_eq : (∫ t in Set.Icc (0 : ℝ) ((N : ℝ) + 1), h t ∂volume).re =
      ∫ t in Set.Icc (0 : ℝ) ((N : ℝ) + 1), (h t).re ∂volume :=
    (Complex.reCLM.integral_comp_comm hint).symm
  have him_eq : (∫ t in Set.Icc (0 : ℝ) ((N : ℝ) + 1), h t ∂volume).im =
      ∫ t in Set.Icc (0 : ℝ) ((N : ℝ) + 1), (h t).im ∂volume :=
    (Complex.imCLM.integral_comp_comm hint).symm
  simp only [avgR, hinv, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, hre_eq, him_eq]
  refine ⟨mul_nonneg (inv_nonneg.mpr hMpos.le)
    (integral_nonneg_of_ae (ae_restrict_of_ae (hpos.mono fun _ ht => ht.1))), ?_⟩
  have him0 : ∫ t in Set.Icc (0 : ℝ) ((N : ℝ) + 1), (h t).im ∂volume = 0 := by
    rw [integral_congr_ae (ae_restrict_of_ae (hpos.mono fun _ ht => ht.2)), integral_zero]
  rw [him0, mul_zero]

lemma banachLimR_sum (𝒰 : Ultrafilter ℕ) {ι : Type*} (s : Finset ι) (H : ι → ℝ → ℂ)
    (hH : ∀ i ∈ s, AEStronglyMeasurable (H i) volume ∧ ∃ C, 0 ≤ C ∧ ∀ᵐ t ∂volume, ‖H i t‖ ≤ C) :
    banachLimR 𝒰 (fun t => ∑ i ∈ s, H i t) = ∑ i ∈ s, banachLimR 𝒰 (H i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change uLim 𝒰 (fun N => avgR N (fun _ => 0)) = 0
    simp [avgR, uLim_const]
  | @insert a s ha ih =>
    obtain ⟨hm1, C1, hC10, hC1⟩ := hH a (Finset.mem_insert_self a s)
    have hms : AEStronglyMeasurable (fun t => ∑ i ∈ s, H i t) volume :=
      Finset.aestronglyMeasurable_fun_sum s fun i hi => (hH i (Finset.mem_insert_of_mem hi)).1
    have hCs_ex : ∃ C, 0 ≤ C ∧ ∀ᵐ t ∂volume, ‖∑ i ∈ s, H i t‖ ≤ C := by
      choose Ci hCi0 hCi using fun i : s => (hH i.1 (Finset.mem_insert_of_mem i.2)).2
      refine ⟨∑ i : s, Ci i, Finset.sum_nonneg fun i _ => hCi0 i, ?_⟩
      have hall : ∀ᵐ t ∂volume, ∀ i : s, ‖H i.1 t‖ ≤ Ci i := ae_all_iff.mpr hCi
      filter_upwards [hall] with t ht
      calc ‖∑ i ∈ s, H i t‖ ≤ ∑ i ∈ s, ‖H i t‖ := norm_sum_le _ _
        _ = ∑ i : s, ‖H i.1 t‖ := (Finset.sum_coe_sort s fun i => ‖H i t‖).symm
        _ ≤ ∑ i : s, Ci i := Finset.sum_le_sum fun i _ => ht i
    obtain ⟨C2, hC20, hC2⟩ := hCs_ex
    have heq : (fun t => ∑ i ∈ insert a s, H i t) = fun t => H a t + ∑ i ∈ s, H i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha, banachLimR_add 𝒰 hC10 hC20 hm1 hms hC1 hC2,
      ih (fun i hi => hH i (Finset.mem_insert_of_mem hi))]

lemma banachLimR_shift (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (a : ℝ) {h : ℝ → ℂ} {C : ℝ} (hC0 : 0 ≤ C)
    (hm : AEStronglyMeasurable h volume) (hC : ∀ᵐ t ∂volume, ‖h t‖ ≤ C) :
    banachLimR 𝒰 (fun t => h (a + t)) = banachLimR 𝒰 h := by
  classical
  let h0 : ℝ → ℂ := fun t => if ‖h t‖ ≤ C then h t else 0
  have hh0_ae : h =ᵐ[volume] h0 := by
    filter_upwards [hC] with t ht; simp [h0, ht]
  have hh0_shift_ae : (fun t => h (a + t)) =ᵐ[volume] fun t => h0 (a + t) :=
    (measurePreserving_add_left (volume : Measure ℝ) a).quasiMeasurePreserving.ae_eq_comp hh0_ae
  rw [banachLimR_congr_ae 𝒰 hh0_shift_ae, banachLimR_congr_ae 𝒰 hh0_ae]
  have hh0_meas : AEStronglyMeasurable h0 volume := hm.congr hh0_ae
  have hh0_bound : ∀ t, ‖h0 t‖ ≤ C := fun t => by
    by_cases ht : ‖h t‖ ≤ C
    · simp [h0, ht]
    · simp [h0, ht, hC0]
  have hh0_int : ∀ u v : ℝ, IntervalIntegrable h0 volume u v := fun u v => by
    rw [intervalIntegrable_iff]
    refine (integrableOn_const (hs := by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
      (C := C)).mono' hh0_meas.restrict (Eventually.of_forall hh0_bound)
  have hdiff : ∀ N : ℕ, avgR N (fun t => h0 (a + t)) - avgR N h0 =
      (((N : ℂ) + 1)⁻¹) *
        ((∫ t in ((N : ℝ) + 1)..(a + ((N : ℝ) + 1)), h0 t) - ∫ t in (0 : ℝ)..a, h0 t) := fun N => by
    have hMnn : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    simp only [avgR, ← mul_sub]
    congr 1
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hMnn, ← intervalIntegral.integral_of_le hMnn,
      intervalIntegral.integral_comp_add_left (f := h0) (d := a), add_zero]
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hh0_int 0 a)
      (hh0_int a (a + ((N : ℝ) + 1)))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hh0_int 0 ((N : ℝ) + 1))
      (hh0_int ((N : ℝ) + 1) (a + ((N : ℝ) + 1)))
    linear_combination h1 - h2
  have ht0 : Tendsto (fun N => avgR N (fun t => h0 (a + t)) - avgR N h0) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * |a| * C / ε)
    rw [Filter.eventually_atTop]
    refine ⟨N0, fun N hN => ?_⟩
    rw [dist_zero_right, hdiff N, norm_mul, norm_inv]
    have hMpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hnormN : ‖(N : ℂ) + 1‖ = (N : ℝ) + 1 := by
      rw [show (N : ℂ) + 1 = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
    rw [hnormN]
    have hb1 : ‖∫ t in ((N : ℝ) + 1)..(a + ((N : ℝ) + 1)), h0 t‖ ≤ C * |a| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (N : ℝ) + 1)
        (b := a + ((N : ℝ) + 1)) (C := C) (f := h0) (fun t _ => hh0_bound t)
      rw [add_sub_cancel_right] at h; exact h
    have hb2 : ‖∫ t in (0 : ℝ)..a, h0 t‖ ≤ C * |a| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a) (C := C)
        (f := h0) (fun t _ => hh0_bound t)
      simpa using h
    have htot : ‖(∫ t in ((N : ℝ) + 1)..(a + ((N : ℝ) + 1)), h0 t) - ∫ t in (0 : ℝ)..a, h0 t‖ ≤
        2 * |a| * C := by
      calc _ ≤ ‖∫ t in ((N : ℝ) + 1)..(a + ((N : ℝ) + 1)), h0 t‖ + ‖∫ t in (0 : ℝ)..a, h0 t‖ :=
            norm_sub_le _ _
        _ ≤ C * |a| + C * |a| := add_le_add hb1 hb2
        _ = 2 * |a| * C := by ring
    have hlt : 2 * |a| * C < (N0 : ℝ) * ε := (div_lt_iff₀ hε).mp hN0
    have hle : (N0 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    have hlt2 : 2 * |a| * C < ε * ((N : ℝ) + 1) := by nlinarith
    calc ((N : ℝ) + 1)⁻¹ * ‖_‖
        ≤ ((N : ℝ) + 1)⁻¹ * (2 * |a| * C) :=
          mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hMpos.le)
      _ = (2 * |a| * C) / ((N : ℝ) + 1) := by ring
      _ < ε := (div_lt_iff₀ hMpos).mpr hlt2
  apply sub_eq_zero.mp
  have ha_meas : AEStronglyMeasurable (fun t => h0 (a + t)) volume :=
    hh0_meas.comp_measurePreserving (measurePreserving_add_left (volume : Measure ℝ) a)
  have ha : ∃ C', ∀ N, ‖avgR N (fun t => h0 (a + t))‖ ≤ C' :=
    ⟨C, norm_avgR_le hC0 ha_meas (Eventually.of_forall fun _ => hh0_bound _)⟩
  have hb : ∃ C', ∀ N, ‖avgR N h0‖ ≤ C' :=
    ⟨C, norm_avgR_le hC0 hh0_meas (Eventually.of_forall hh0_bound)⟩
  have hneg := uLim_smul 𝒰 (-1 : ℂ) hb
  have hadd := uLim_add 𝒰 (b := fun N => -avgR N h0) ha
    ⟨C, fun N => by simpa using norm_avgR_le hC0 hh0_meas (Eventually.of_forall hh0_bound) N⟩
  have hsub_uLim : banachLimR 𝒰 (fun t => h0 (a + t)) - banachLimR 𝒰 h0 =
      uLim 𝒰 (fun N => avgR N (fun t => h0 (a + t)) - avgR N h0) := by
    change uLim 𝒰 _ - uLim 𝒰 _ = _
    rw [sub_eq_add_neg, show -uLim 𝒰 (fun N => avgR N h0) = uLim 𝒰 (fun N => -avgR N h0) by
      simpa using hneg.symm, ← hadd]
    rfl
  rw [hsub_uLim]
  exact uLim_eq_of_tendsto 𝒰 (ht0.mono_left h𝒰)

noncomputable def chirpR (t : ℝ) : ℂ :=
  (((1 - (t - (⌊t⌋ : ℝ)) : ℝ) : ℂ)) * ec (⌊t⌋ - 1) +
  (((t - (⌊t⌋ : ℝ) : ℝ) : ℂ)) * ec ⌊t⌋

lemma chirpR_on (k : ℤ) (t : ℝ) (hkt : (k : ℝ) ≤ t) (htk : t ≤ (k : ℝ) + 1) :
    chirpR t = (((1 - (t - (k : ℝ)) : ℝ) : ℂ)) * ec (k - 1) +
      (((t - (k : ℝ) : ℝ) : ℂ)) * ec k := by
  rcases lt_or_eq_of_le htk with hlt | rfl
  · have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨hkt, hlt⟩
    simp only [chirpR, hfl]
  · have hfl : ⌊(k : ℝ) + 1⌋ = k + 1 := by
      rw [show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; rfl, Int.floor_intCast]
    simp only [chirpR, hfl]
    push_cast; ring

lemma norm_chirpR (t : ℝ) : ‖chirpR t‖ ≤ 1 := by
  set u : ℝ := t - (⌊t⌋ : ℝ)
  have h0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le t)
  have h1 : u ≤ 1 := by linarith [Int.lt_floor_add_one t]
  have hdef : chirpR t = ((1 - u : ℝ) : ℂ) * ec (⌊t⌋ - 1) + (u : ℂ) * ec ⌊t⌋ := rfl
  rw [hdef]
  calc ‖((1 - u : ℝ) : ℂ) * ec (⌊t⌋ - 1) + (u : ℂ) * ec ⌊t⌋‖
      ≤ ‖((1 - u : ℝ) : ℂ) * ec (⌊t⌋ - 1)‖ + ‖(u : ℂ) * ec ⌊t⌋‖ := norm_add_le _ _
    _ = |1 - u| * 1 + |u| * 1 := by
        rw [norm_mul, norm_mul, norm_ec, norm_ec, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ = (1 - u) + u := by rw [abs_of_nonneg (by linarith), abs_of_nonneg h0, mul_one, mul_one]
    _ = 1 := by ring

lemma chirpR_lip_seg (k : ℤ) (s t : ℝ) (hks : (k : ℝ) ≤ s) (hsk : s ≤ (k : ℝ) + 1)
    (hkt : (k : ℝ) ≤ t) (htk : t ≤ (k : ℝ) + 1) : ‖chirpR s - chirpR t‖ ≤ 2 * |s - t| := by
  rw [chirpR_on k s hks hsk, chirpR_on k t hkt htk]
  have halg : (((1 - (s - (k : ℝ)) : ℝ) : ℂ) * ec (k - 1) + ((s - (k : ℝ) : ℝ) : ℂ) * ec k) -
      (((1 - (t - (k : ℝ)) : ℝ) : ℂ) * ec (k - 1) + ((t - (k : ℝ) : ℝ) : ℂ) * ec k) =
      ((s - t : ℝ) : ℂ) * (ec k - ec (k - 1)) := by push_cast; ring
  rw [halg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖ec k - ec (k - 1)‖ ≤ 2 := by
    calc ‖ec k - ec (k - 1)‖ ≤ ‖ec k‖ + ‖ec (k - 1)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_ec, norm_ec]; norm_num
  nlinarith [abs_nonneg (s - t)]

lemma chirpR_lip_le (n : ℕ) (s t : ℝ) (hst : s ≤ t) (hn : (⌊t⌋ - ⌊s⌋).toNat = n) :
    ‖chirpR s - chirpR t‖ ≤ 2 * (t - s) := by
  induction n generalizing s t with
  | zero =>
    have hfl : ⌊s⌋ = ⌊t⌋ := by
      have hle : ⌊s⌋ ≤ ⌊t⌋ := Int.floor_mono hst
      omega
    have h1 := chirpR_lip_seg ⌊s⌋ s t (Int.floor_le s) (Int.lt_floor_add_one s).le
      (hfl ▸ Int.floor_le t) (hfl ▸ (Int.lt_floor_add_one t).le)
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at h1
  | succ m ih =>
    have hfl_lt : ⌊s⌋ < ⌊t⌋ := by
      have hle : ⌊s⌋ ≤ ⌊t⌋ := Int.floor_mono hst
      omega
    let r : ℝ := ((⌊s⌋ + 1 : ℤ) : ℝ)
    have hsr : s ≤ r := by simpa [r] using (Int.lt_floor_add_one s).le
    have hrt : r ≤ t := by
      have h1 : ((⌊s⌋ + 1 : ℤ) : ℝ) ≤ (⌊t⌋ : ℝ) := Int.cast_le.mpr hfl_lt
      exact h1.trans (Int.floor_le t)
    have hfl_r : ⌊r⌋ = ⌊s⌋ + 1 := Int.floor_intCast (⌊s⌋ + 1)
    have h1 : ‖chirpR s - chirpR r‖ ≤ 2 * (r - s) := by
      have h := chirpR_lip_seg ⌊s⌋ s r (Int.floor_le s) (Int.lt_floor_add_one s).le
        (by simp [r]) (by simp [r])
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsr)] at h
    have h2 : ‖chirpR r - chirpR t‖ ≤ 2 * (t - r) := ih r t hrt (by rw [hfl_r]; omega)
    calc ‖chirpR s - chirpR t‖ = ‖(chirpR s - chirpR r) + (chirpR r - chirpR t)‖ := by
          congr 1; ring
      _ ≤ ‖chirpR s - chirpR r‖ + ‖chirpR r - chirpR t‖ := norm_add_le _ _
      _ ≤ 2 * (r - s) + 2 * (t - r) := add_le_add h1 h2
      _ = 2 * (t - s) := by ring

lemma chirpR_lip (s t : ℝ) : ‖chirpR s - chirpR t‖ ≤ 2 * |s - t| := by
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact chirpR_lip_le (⌊t⌋ - ⌊s⌋).toNat s t hst rfl
  · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact chirpR_lip_le (⌊s⌋ - ⌊t⌋).toNat t s hts rfl

lemma continuous_chirpR : Continuous chirpR := by
  rw [Metric.continuous_iff]
  intro t0 ε hε
  refine ⟨ε / 3, by linarith, fun t ht => ?_⟩
  rw [dist_eq_norm] at ht ⊢
  rw [Real.norm_eq_abs] at ht
  calc ‖chirpR t - chirpR t0‖ ≤ 2 * |t - t0| := chirpR_lip t t0
    _ < 2 * (ε / 3) := by linarith
    _ < ε := by linarith

lemma integral_Icc_split (F : ℝ → ℂ) (hF : Continuous F) (N : ℕ) :
    ∫ t in Set.Icc (0 : ℝ) ((N : ℝ) + 1), F t ∂volume =
    ∑ k ∈ Finset.range (N + 1), ∫ u in (0 : ℝ)..1, F ((k : ℝ) + u) := by
  have hMnn : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hMnn]
  have hind : ∀ m : ℕ, ∫ t in (0 : ℝ)..(m : ℝ), F t =
      ∑ k ∈ Finset.range m, ∫ u in (0 : ℝ)..1, F ((k : ℝ) + u) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, Finset.sum_range_succ, ← ih,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hF.intervalIntegrable 0 (m : ℝ)) (hF.intervalIntegrable (m : ℝ) ((m : ℝ) + 1))]
      congr 1
      rw [intervalIntegral.integral_comp_add_left (f := F) (d := (m : ℝ)), add_zero]
  simpa [Nat.cast_add, Nat.cast_one] using hind (N + 1)

lemma chirpR_diag (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) :
    banachLimR 𝒰 (fun t => star (chirpR t) * chirpR t) = (2 / 3 : ℂ) := by
  have hcont : Continuous (fun t => star (chirpR t) * chirpR t) :=
    (Complex.continuous_conj.comp continuous_chirpR).mul continuous_chirpR
  have hstep : ∀ k : ℕ, ∫ u in (0 : ℝ)..1, star (chirpR ((k : ℝ) + u)) * chirpR ((k : ℝ) + u) =
      (2 / 3 : ℂ) + (1 / 6 : ℂ) * (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + 0)) +
        (1 / 6 : ℂ) * (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + (-1))) := fun k => by
    have hcongr : Set.EqOn (fun u : ℝ => star (chirpR ((k : ℝ) + u)) * chirpR ((k : ℝ) + u))
        (fun u : ℝ => ((((1 - u) ^ 2 + u ^ 2 : ℝ) : ℂ)) +
          (((1 - u) * u : ℝ) : ℂ) * (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + 0) +
            star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + (-1)))) (Set.uIcc 0 1) := by
      intro u hu
      dsimp only
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
      have hku := chirpR_on (k : ℤ) ((k : ℝ) + u) (by push_cast; linarith [hu.1])
        (by push_cast; linarith [hu.2])
      rw [show (k : ℝ) + u - ((k : ℤ) : ℝ) = u by push_cast; ring] at hku
      rw [hku]
      have he1 : (starRingEnd ℂ) (ec ((k : ℤ) - 1)) * ec ((k : ℤ) - 1) = 1 := by
        rw [Complex.conj_mul', norm_ec]; norm_num
      have he2 : (starRingEnd ℂ) (ec (k : ℤ)) * ec (k : ℤ) = 1 := by
        rw [Complex.conj_mul', norm_ec]; norm_num
      simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [show (k : ℤ) + (-1) = (k : ℤ) - 1 by ring, show (k : ℤ) + 0 = (k : ℤ) by ring]
      have h1 : (((1 - u : ℝ) : ℂ) * (starRingEnd ℂ) (ec ((k : ℤ) - 1)) +
          (u : ℂ) * (starRingEnd ℂ) (ec (k : ℤ))) *
          (((1 - u : ℝ) : ℂ) * ec ((k : ℤ) - 1) + (u : ℂ) * ec (k : ℤ)) =
          ((1 - (u : ℂ)) ^ 2) * ((starRingEnd ℂ) (ec ((k : ℤ) - 1)) * ec ((k : ℤ) - 1)) +
          ((u : ℂ) ^ 2) * ((starRingEnd ℂ) (ec (k : ℤ)) * ec (k : ℤ)) +
          (1 - (u : ℂ)) * (u : ℂ) * ((starRingEnd ℂ) (ec ((k : ℤ) - 1)) * ec (k : ℤ) +
            (starRingEnd ℂ) (ec (k : ℤ)) * ec ((k : ℤ) - 1)) := by push_cast; ring
      rw [h1, he1, he2]; push_cast; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hI1 : ∫ u in (0 : ℝ)..1, ((((1 - u) ^ 2 + u ^ 2 : ℝ) : ℂ)) = (2 / 3 : ℂ) := by
      have hr : ∫ u in (0 : ℝ)..1, ((1 - u) ^ 2 + u ^ 2 : ℝ) = (2 / 3 : ℝ) := by
        have heq : (fun u : ℝ => (1 - u) ^ 2 + u ^ 2) = fun u => (1 : ℝ) - 2 * u + 2 * u ^ 2 := by
          ext u; ring
        rw [heq, intervalIntegral.integral_add
            ((by fun_prop : Continuous fun u : ℝ => (1 : ℝ) - 2 * u).intervalIntegrable 0 1)
            ((by fun_prop : Continuous fun u : ℝ => 2 * u ^ 2).intervalIntegrable 0 1),
          intervalIntegral.integral_sub
            (continuous_const.intervalIntegrable 0 1)
            ((by fun_prop : Continuous fun u : ℝ => 2 * u).intervalIntegrable 0 1),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, integral_id, integral_pow]
        norm_num
      have hcomp : ∫ u in (0 : ℝ)..1, ((((1 - u) ^ 2 + u ^ 2 : ℝ) : ℂ)) =
          ((∫ u in (0 : ℝ)..1, ((1 - u) ^ 2 + u ^ 2 : ℝ) : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        exact Complex.ofRealCLM.integral_comp_comm
          ((by fun_prop : Continuous fun u : ℝ => (1 - u) ^ 2 + u ^ 2).integrableOn_Ioc)
      rw [hcomp, hr]; norm_num
    have hI2 : ∫ u in (0 : ℝ)..1, (((1 - u) * u : ℝ) : ℂ) = (1 / 6 : ℂ) := by
      have hr : ∫ u in (0 : ℝ)..1, ((1 - u) * u : ℝ) = (1 / 6 : ℝ) := by
        have heq : (fun u : ℝ => (1 - u) * u) = fun u => u - u ^ 2 := by ext u; ring
        rw [heq, intervalIntegral.integral_sub
            ((by fun_prop : Continuous fun u : ℝ => u).intervalIntegrable 0 1)
            ((by fun_prop : Continuous fun u : ℝ => u ^ 2).intervalIntegrable 0 1),
          integral_id, integral_pow]
        norm_num
      have hcomp : ∫ u in (0 : ℝ)..1, (((1 - u) * u : ℝ) : ℂ) =
          ((∫ u in (0 : ℝ)..1, ((1 - u) * u : ℝ) : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        exact Complex.ofRealCLM.integral_comp_comm
          ((by fun_prop : Continuous fun u : ℝ => (1 - u) * u).integrableOn_Ioc)
      rw [hcomp, hr]; norm_num
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun u : ℝ =>
          ((((1 - u) ^ 2 + u ^ 2 : ℝ) : ℂ))).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun u : ℝ => (((1 - u) * u : ℝ) : ℂ) *
          (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + 0) +
            star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + (-1)))).intervalIntegrable 0 1),
      intervalIntegral.integral_mul_const, hI1, hI2]
    ring
  have htend : Tendsto (fun N => avgR N (fun t => star (chirpR t) * chirpR t))
      atTop (𝓝 (2 / 3 : ℂ)) := by
    have heq : (fun N : ℕ => avgR N (fun t => star (chirpR t) * chirpR t)) =
        fun N : ℕ => (2 / 3 : ℂ) +
          (1 / 6 : ℂ) * ((((N : ℂ) + 1)⁻¹) * ∑ k ∈ Finset.range (N + 1),
            star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + 0)) +
          (1 / 6 : ℂ) * ((((N : ℂ) + 1)⁻¹) * ∑ k ∈ Finset.range (N + 1),
            star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + (-1))) := by
      ext N
      have hMne : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
      simp only [avgR, integral_Icc_split _ hcont N, hstep, Finset.sum_add_distrib,
        Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, mul_add, Nat.cast_add, Nat.cast_one]
      have hc : (((N : ℂ) + 1)⁻¹) * (((N : ℂ) + 1) * (2 / 3 : ℂ)) = (2 / 3 : ℂ) := by
        rw [← mul_assoc, inv_mul_cancel₀ hMne, one_mul]
      rw [hc]; ring
    rw [heq]
    have h1 := (tendsto_const_nhds (x := (1 / 6 : ℂ))).mul (ec_prod_tendsto (-1) 0 (by omega))
    have h2 := (tendsto_const_nhds (x := (1 / 6 : ℂ))).mul (ec_prod_tendsto 0 (-1) (by omega))
    simpa using ((tendsto_const_nhds (x := (2 / 3 : ℂ))).add h1).add h2
  exact uLim_eq_of_tendsto 𝒰 (htend.mono_left h𝒰)

lemma chirpR_ortho_shift (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (d : ℝ) (hd : 4 ≤ |d|) :
    banachLimR 𝒰 (fun t => star (chirpR t) * chirpR (t + d)) = 0 := by
  set m : ℤ := ⌊d⌋
  set α : ℝ := d - (m : ℝ)
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le d)
  have hα1 : α < 1 := by linarith [Int.lt_floor_add_one d]
  have hm_abs : 3 ≤ m ∨ m ≤ -3 := by
    rcases le_or_gt 0 d with hd0 | hd0
    · rw [abs_of_nonneg hd0] at hd
      have h4 : (4 : ℤ) ≤ m := Int.le_floor.mpr (by exact_mod_cast hd)
      exact Or.inl (by omega)
    · rw [abs_of_neg hd0] at hd
      have hlt : (m : ℝ) ≤ -4 := le_trans (Int.floor_le d) (by linarith)
      have h4 : m ≤ -4 := by exact_mod_cast hlt
      exact Or.inr (by omega)
  have hcont : Continuous (fun t => star (chirpR t) * chirpR (t + d)) :=
    (Complex.continuous_conj.comp continuous_chirpR).mul
      (continuous_chirpR.comp (continuous_id.add continuous_const))
  let c00 : ℂ := ∫ u in (0 : ℝ)..(1 - α), (((1 - u) * (1 - (u + α)) : ℝ) : ℂ)
  let c01 : ℂ := ∫ u in (0 : ℝ)..(1 - α), (((1 - u) * (u + α) : ℝ) : ℂ)
  let c10 : ℂ := ∫ u in (0 : ℝ)..(1 - α), ((u * (1 - (u + α)) : ℝ) : ℂ)
  let c11 : ℂ := ∫ u in (0 : ℝ)..(1 - α), ((u * (u + α) : ℝ) : ℂ)
  let d01 : ℂ := ∫ u in (1 - α)..(1 : ℝ), (((1 - u) * (2 - (u + α)) : ℝ) : ℂ)
  let d02 : ℂ := ∫ u in (1 - α)..(1 : ℝ), (((1 - u) * (u + α - 1) : ℝ) : ℂ)
  let d11 : ℂ := ∫ u in (1 - α)..(1 : ℝ), ((u * (2 - (u + α)) : ℝ) : ℂ)
  let d12 : ℂ := ∫ u in (1 - α)..(1 : ℝ), ((u * (u + α - 1) : ℝ) : ℂ)
  have hstep : ∀ k : ℕ, ∫ u in (0 : ℝ)..1, star (chirpR ((k : ℝ) + u)) * chirpR ((k : ℝ) + u + d) =
      c00 * (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + (m - 1))) +
      c01 * (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + m)) +
      c10 * (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + (m - 1))) +
      c11 * (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + m)) +
      d01 * (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + m)) +
      d02 * (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + (m + 1))) +
      d11 * (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + m)) +
      d12 * (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + (m + 1))) := fun k => by
    have hsub_cont :
        Continuous (fun u : ℝ => star (chirpR ((k : ℝ) + u)) * chirpR ((k : ℝ) + u + d)) :=
      hcont.comp (continuous_const.add continuous_id)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hsub_cont.intervalIntegrable 0 (1 - α)) (hsub_cont.intervalIntegrable (1 - α) 1)]
    have hleft : ∫ u in (0 : ℝ)..(1 - α), star (chirpR ((k : ℝ) + u)) * chirpR ((k : ℝ) + u + d) =
        c00 * (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + (m - 1))) +
        c01 * (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + m)) +
        c10 * (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + (m - 1))) +
        c11 * (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + m)) := by
      have hcongr : Set.EqOn (fun u : ℝ => star (chirpR ((k : ℝ) + u)) * chirpR ((k : ℝ) + u + d))
          (fun u : ℝ =>
            (((1 - u) * (1 - (u + α)) : ℝ) : ℂ) *
              (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + (m - 1))) +
            (((1 - u) * (u + α) : ℝ) : ℂ) *
              (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + m)) +
            ((u * (1 - (u + α)) : ℝ) : ℂ) *
              (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + (m - 1))) +
            ((u * (u + α) : ℝ) : ℂ) *
              (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + m))) (Set.uIcc 0 (1 - α)) := by
        intro u hu
        dsimp only
        rw [Set.uIcc_of_le (by linarith)] at hu
        have h1 := chirpR_on (k : ℤ) ((k : ℝ) + u) (by push_cast; linarith [hu.1])
          (by push_cast; linarith [hu.2])
        have h2 := chirpR_on ((k : ℤ) + m) ((k : ℝ) + u + d)
          (by push_cast; linarith [hu.1, show d = (m : ℝ) + α by simp [α]])
          (by push_cast; linarith [hu.2, show d = (m : ℝ) + α by simp [α]])
        rw [show (k : ℝ) + u - ((k : ℤ) : ℝ) = u by push_cast; ring] at h1
        rw [show (k : ℝ) + u + d - (((k : ℤ) + m : ℤ) : ℝ) = u + α by
          push_cast; simp [α]; ring] at h2
        rw [h1, h2]
        simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
        rw [show (k : ℤ) + (-1) = (k : ℤ) - 1 by ring, show (k : ℤ) + 0 = (k : ℤ) by ring,
          show (k : ℤ) + (m - 1) = (k : ℤ) + m - 1 by ring]
        push_cast; ring
      have hc00 : Continuous fun u : ℝ =>
          (((1 - u) * (1 - (u + α)) : ℝ) : ℂ) *
            (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + (m - 1))) := by
        fun_prop
      have hc01 : Continuous fun u : ℝ =>
          (((1 - u) * (u + α) : ℝ) : ℂ) *
            (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + m)) := by fun_prop
      have hc10 : Continuous fun u : ℝ =>
          ((u * (1 - (u + α)) : ℝ) : ℂ) *
            (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + (m - 1))) := by fun_prop
      have hc11 : Continuous fun u : ℝ =>
          ((u * (u + α) : ℝ) : ℂ) * (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + m)) := by fun_prop
      have hc01s : Continuous fun u : ℝ =>
          (((1 - u) * (1 - (u + α)) : ℝ) : ℂ) *
            (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + (m - 1))) +
          (((1 - u) * (u + α) : ℝ) : ℂ) *
            (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + m)) := hc00.add hc01
      have hc012s : Continuous fun u : ℝ =>
          (((1 - u) * (1 - (u + α)) : ℝ) : ℂ) *
            (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + (m - 1))) +
          (((1 - u) * (u + α) : ℝ) : ℂ) * (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + m)) +
          ((u * (1 - (u + α)) : ℝ) : ℂ) * (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + (m - 1))) :=
        hc01s.add hc10
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_add (hc012s.intervalIntegrable _ _) (hc11.intervalIntegrable _ _),
        intervalIntegral.integral_add (hc01s.intervalIntegrable _ _) (hc10.intervalIntegrable _ _),
        intervalIntegral.integral_add (hc00.intervalIntegrable _ _) (hc01.intervalIntegrable _ _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    have hright : ∫ u in (1 - α)..(1 : ℝ), star (chirpR ((k : ℝ) + u)) * chirpR ((k : ℝ) + u + d) =
        d01 * (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + m)) +
        d02 * (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + (m + 1))) +
        d11 * (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + m)) +
        d12 * (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + (m + 1))) := by
      have hcongr : Set.EqOn (fun u : ℝ => star (chirpR ((k : ℝ) + u)) * chirpR ((k : ℝ) + u + d))
          (fun u : ℝ =>
            (((1 - u) * (2 - (u + α)) : ℝ) : ℂ) *
              (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + m)) +
            (((1 - u) * (u + α - 1) : ℝ) : ℂ) *
              (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + (m + 1))) +
            ((u * (2 - (u + α)) : ℝ) : ℂ) *
              (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + m)) +
            ((u * (u + α - 1) : ℝ) : ℂ) *
              (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + (m + 1)))) (Set.uIcc (1 - α) 1) := by
        intro u hu
        dsimp only
        rw [Set.uIcc_of_le (by linarith)] at hu
        have h1 := chirpR_on (k : ℤ) ((k : ℝ) + u) (by push_cast; linarith [hu.1])
          (by push_cast; linarith [hu.2])
        have h2 := chirpR_on ((k : ℤ) + m + 1) ((k : ℝ) + u + d)
          (by push_cast; linarith [hu.1, show d = (m : ℝ) + α by simp [α]])
          (by push_cast; linarith [hu.2, show d = (m : ℝ) + α by simp [α]])
        rw [show (k : ℝ) + u - ((k : ℤ) : ℝ) = u by push_cast; ring] at h1
        rw [show (k : ℝ) + u + d - (((k : ℤ) + m + 1 : ℤ) : ℝ) = u + α - 1 by
          push_cast; simp [α]; ring] at h2
        rw [h1, h2]
        simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
        rw [show (k : ℤ) + (-1) = (k : ℤ) - 1 by ring, show (k : ℤ) + 0 = (k : ℤ) by ring,
          show (k : ℤ) + m + 1 - 1 = (k : ℤ) + m by ring,
          show (k : ℤ) + (m + 1) = (k : ℤ) + m + 1 by ring]
        push_cast; ring
      have hd01 : Continuous fun u : ℝ =>
          (((1 - u) * (2 - (u + α)) : ℝ) : ℂ) *
            (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + m)) := by
        fun_prop
      have hd02 : Continuous fun u : ℝ =>
          (((1 - u) * (u + α - 1) : ℝ) : ℂ) *
            (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + (m + 1))) := by
        fun_prop
      have hd11 : Continuous fun u : ℝ =>
          ((u * (2 - (u + α)) : ℝ) : ℂ) *
            (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + m)) := by fun_prop
      have hd12 : Continuous fun u : ℝ =>
          ((u * (u + α - 1) : ℝ) : ℂ) *
            (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + (m + 1))) := by fun_prop
      have hd01s : Continuous fun u : ℝ =>
          (((1 - u) * (2 - (u + α)) : ℝ) : ℂ) * (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + m)) +
          (((1 - u) * (u + α - 1) : ℝ) : ℂ) *
            (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + (m + 1))) :=
        hd01.add hd02
      have hd012s : Continuous fun u : ℝ =>
          (((1 - u) * (2 - (u + α)) : ℝ) : ℂ) * (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + m)) +
          (((1 - u) * (u + α - 1) : ℝ) : ℂ) *
            (star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + (m + 1))) +
          ((u * (2 - (u + α)) : ℝ) : ℂ) *
            (star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + m)) := hd01s.add hd11
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_add (hd012s.intervalIntegrable _ _) (hd12.intervalIntegrable _ _),
        intervalIntegral.integral_add (hd01s.intervalIntegrable _ _) (hd11.intervalIntegrable _ _),
        intervalIntegral.integral_add (hd01.intervalIntegrable _ _) (hd02.intervalIntegrable _ _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    rw [hleft, hright]; ring
  have htend : Tendsto (fun N => avgR N (fun t => star (chirpR t) * chirpR (t + d)))
      atTop (𝓝 0) := by
    have heq : (fun N : ℕ => avgR N (fun t => star (chirpR t) * chirpR (t + d))) = fun N : ℕ =>
        c00 * ((((N : ℂ) + 1)⁻¹) * ∑ k ∈ Finset.range (N + 1),
          star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + (m - 1))) +
        c01 * ((((N : ℂ) + 1)⁻¹) * ∑ k ∈ Finset.range (N + 1),
          star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + m)) +
        c10 * ((((N : ℂ) + 1)⁻¹) * ∑ k ∈ Finset.range (N + 1),
          star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + (m - 1))) +
        c11 * ((((N : ℂ) + 1)⁻¹) * ∑ k ∈ Finset.range (N + 1),
          star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + m)) +
        d01 * ((((N : ℂ) + 1)⁻¹) * ∑ k ∈ Finset.range (N + 1),
          star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + m)) +
        d02 * ((((N : ℂ) + 1)⁻¹) * ∑ k ∈ Finset.range (N + 1),
          star (ec ((k : ℤ) + (-1))) * ec ((k : ℤ) + (m + 1))) +
        d11 * ((((N : ℂ) + 1)⁻¹) * ∑ k ∈ Finset.range (N + 1),
          star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + m)) +
        d12 * ((((N : ℂ) + 1)⁻¹) * ∑ k ∈ Finset.range (N + 1),
          star (ec ((k : ℤ) + 0)) * ec ((k : ℤ) + (m + 1))) := by
      ext N
      simp only [avgR, integral_Icc_split _ hcont N, hstep, Finset.sum_add_distrib,
        ← Finset.mul_sum,
        mul_add]
      ring
    rw [heq]
    have h1 := (tendsto_const_nhds (x := c00)).mul (ec_prod_tendsto (-1) (m - 1) (by omega))
    have h2 := (tendsto_const_nhds (x := c01)).mul (ec_prod_tendsto (-1) m (by omega))
    have h3 := (tendsto_const_nhds (x := c10)).mul (ec_prod_tendsto 0 (m - 1) (by omega))
    have h4 := (tendsto_const_nhds (x := c11)).mul (ec_prod_tendsto 0 m (by omega))
    have h5 := (tendsto_const_nhds (x := d01)).mul (ec_prod_tendsto (-1) m (by omega))
    have h6 := (tendsto_const_nhds (x := d02)).mul (ec_prod_tendsto (-1) (m + 1) (by omega))
    have h7 := (tendsto_const_nhds (x := d11)).mul (ec_prod_tendsto 0 m (by omega))
    have h8 := (tendsto_const_nhds (x := d12)).mul (ec_prod_tendsto 0 (m + 1) (by omega))
    simpa using ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8
  exact uLim_eq_of_tendsto 𝒰 (htend.mono_left h𝒰)

lemma chirpR_bessel (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (f : ℝ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hfm : AEStronglyMeasurable f volume)
    (hf : ∀ᵐ t ∂volume, ‖f t‖ ≤ M) (K : ℕ) (xSeq : ℕ → ℝ)
    (hsep : ∀ i j : ℕ, i ≠ j → 4 ≤ |xSeq i - xSeq j|) :
    ∑ j ∈ Finset.range K, ‖banachLimR 𝒰 (fun t => chirpR (t - xSeq j) * f t)‖ ^ 2 ≤
      (2 / 3 : ℝ) * M ^ 2 := by
  let u (j : ℕ) (t : ℝ) : ℂ := chirpR (t - xSeq j)
  have hu_cont : ∀ j, Continuous (u j) := fun j =>
    continuous_chirpR.comp (continuous_id.sub continuous_const)
  have hu_ortho : ∀ i j : ℕ, banachLimR 𝒰 (fun t => u i t * star (u j t)) =
      if i = j then (2 / 3 : ℂ) else 0 := fun i j => by
    by_cases hij : i = j
    · subst hij
      have h1 : (fun t => u i t * star (u i t)) =
          fun t => star (chirpR (t - xSeq i)) * chirpR (t - xSeq i) := by
        ext t; simp only [u, mul_comm]
      rw [h1, if_pos rfl]
      have hsh := banachLimR_shift 𝒰 h𝒰 (xSeq i) (C := 1) zero_le_one
        (h := fun t => star (chirpR (t - xSeq i)) * chirpR (t - xSeq i))
        (((continuous_star.comp (hu_cont i)).mul (hu_cont i)).aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          rw [norm_mul, norm_star]
          exact (mul_le_mul (norm_chirpR _) (norm_chirpR _) (norm_nonneg _) zero_le_one).trans
            (by rw [one_mul]))
      rw [← hsh]
      simpa [add_sub_cancel_left] using chirpR_diag 𝒰 h𝒰
    · rw [if_neg hij]
      have hsh := banachLimR_shift 𝒰 h𝒰 (xSeq j) (C := 1) zero_le_one
        (h := fun t => u i t * star (u j t))
        (((hu_cont i).mul (continuous_star.comp (hu_cont j))).aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          rw [norm_mul, norm_star]
          exact (mul_le_mul (norm_chirpR _) (norm_chirpR _) (norm_nonneg _) zero_le_one).trans
            (by rw [one_mul]))
      rw [← hsh]
      have heq : (fun t => u i (xSeq j + t) * star (u j (xSeq j + t))) =
          fun t => star (chirpR t) * chirpR (t + (xSeq j - xSeq i)) := by
        ext t; simp only [u]
        rw [mul_comm, show xSeq j + t - xSeq j = t by ring,
          show xSeq j + t - xSeq i = t + (xSeq j - xSeq i) by ring]
      rw [heq]
      refine chirpR_ortho_shift 𝒰 h𝒰 (xSeq j - xSeq i) ?_
      rw [abs_sub_comm]; exact hsep i j hij
  let c (j : ℕ) : ℂ := banachLimR 𝒰 (fun t => u j t * f t)
  let w (t : ℝ) : ℂ := f t - ∑ j ∈ Finset.range K, ((3 / 2 : ℂ) * c j) * star (u j t)
  have hw_meas : AEStronglyMeasurable w volume :=
    hfm.sub (continuous_finsetSum (Finset.range K) fun j _ =>
      continuous_const.mul (continuous_star.comp (hu_cont j))).aestronglyMeasurable
  set Cw : ℝ := M + ∑ j ∈ Finset.range K, (3 / 2 : ℝ) * ‖c j‖
  have hw_bound : ∀ᵐ t ∂volume, ‖w t‖ ≤ Cw := by
    filter_upwards [hf] with t ht
    calc ‖w t‖ ≤ ‖f t‖ + ‖∑ j ∈ Finset.range K, ((3 / 2 : ℂ) * c j) * star (u j t)‖ :=
          norm_sub_le _ _
      _ ≤ M + ∑ j ∈ Finset.range K, ‖((3 / 2 : ℂ) * c j) * star (u j t)‖ :=
          add_le_add ht (norm_sum_le _ _)
      _ ≤ Cw := by
          simp only [Cw]; gcongr with j _
          rw [norm_mul, norm_mul, norm_star, show ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) by norm_num]
          calc (3 / 2 : ℝ) * ‖c j‖ * ‖u j t‖ ≤ (3 / 2 : ℝ) * ‖c j‖ * 1 :=
                mul_le_mul_of_nonneg_left (norm_chirpR _) (by positivity)
            _ = (3 / 2 : ℝ) * ‖c j‖ := mul_one _
  have hpos : 0 ≤ (banachLimR 𝒰 (fun t => star (w t) * w t)).re :=
    (banachLimR_nonneg 𝒰 (sq_nonneg Cw) (h := fun t => star (w t) * w t)
      ((continuous_star.comp_aestronglyMeasurable hw_meas).mul hw_meas)
      (by filter_upwards [hw_bound] with t ht
          rw [norm_mul, norm_star, ← sq]
          exact pow_le_pow_left₀ (norm_nonneg _) ht 2)
      (Eventually.of_forall fun t => by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨sq_nonneg _, rfl⟩)).1
  have hexpand : ∀ t : ℝ, star (w t) * w t =
      star (f t) * f t +
      (∑ j ∈ Finset.range K, (-(3 / 2 : ℂ) * c j) * (star (f t) * star (u j t))) +
      (∑ j ∈ Finset.range K, (-(3 / 2 : ℂ) * star (c j)) * (u j t * f t)) +
      (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        ((9 / 4 : ℂ) * star (c i) * c j) * (u i t * star (u j t))) := fun t => by
    have h32s : star (3 / 2 : ℂ) = (3 / 2 : ℂ) := by
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.star_def, Complex.conj_ofReal]
    set S : ℂ := ∑ j ∈ Finset.range K, ((3 / 2 : ℂ) * c j) * star (u j t)
    have hw_eq : star (w t) * w t =
        star (f t) * f t - star (f t) * S - star S * f t + star S * S := by
      simp only [w, S, star_sub]; ring
    have hS1 : -star (f t) * S =
        ∑ j ∈ Finset.range K, (-(3 / 2 : ℂ) * c j) * (star (f t) * star (u j t)) := by
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hS2 : -star S * f t =
        ∑ j ∈ Finset.range K, (-(3 / 2 : ℂ) * star (c j)) * (u j t * f t) := by
      simp only [S, star_sum, star_mul', star_star, h32s, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hS3 : star S * S =
        ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
          ((9 / 4 : ℂ) * star (c i) * c j) * (u i t * star (u j t)) := by
      simp only [S, star_sum, star_mul', star_star, h32s]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    rw [hw_eq, ← hS3, show star (f t) * f t - star (f t) * S - star S * f t + star S * S =
      star (f t) * f t + (-star (f t) * S) + (-star S * f t) + star S * S by ring, hS1, hS2]
  have hm_ff : AEStronglyMeasurable (fun t => star (f t) * f t) volume :=
    (continuous_star.comp_aestronglyMeasurable hfm).mul hfm
  have hb_ff : ∀ᵐ t ∂volume, ‖star (f t) * f t‖ ≤ M ^ 2 := by
    filter_upwards [hf] with t ht
    rw [norm_mul, norm_star, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hH1 : ∀ j ∈ Finset.range K,
      AEStronglyMeasurable (fun t => (-(3 / 2 : ℂ) * c j) * (star (f t) * star (u j t))) volume ∧
      ∃ C, 0 ≤ C ∧ ∀ᵐ t ∂volume, ‖(-(3 / 2 : ℂ) * c j) * (star (f t) * star (u j t))‖ ≤ C :=
    fun j _ =>
      ⟨((continuous_star.comp_aestronglyMeasurable hfm).mul
          (continuous_star.comp (hu_cont j)).aestronglyMeasurable).const_mul _,
        (3 / 2 : ℝ) * ‖c j‖ * M, by positivity, by
        filter_upwards [hf] with t ht
        rw [norm_mul, norm_mul, norm_neg, show ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) by norm_num,
          norm_mul, norm_star, norm_star]
        calc (3 / 2 : ℝ) * ‖c j‖ * (‖f t‖ * ‖u j t‖)
            ≤ (3 / 2 : ℝ) * ‖c j‖ * (M * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul ht (norm_chirpR _) (norm_nonneg _) hM)
                (by positivity)
          _ = (3 / 2 : ℝ) * ‖c j‖ * M := by rw [mul_one]⟩
  have hH2 : ∀ j ∈ Finset.range K,
      AEStronglyMeasurable (fun t => (-(3 / 2 : ℂ) * star (c j)) * (u j t * f t)) volume ∧
      ∃ C, 0 ≤ C ∧ ∀ᵐ t ∂volume, ‖(-(3 / 2 : ℂ) * star (c j)) * (u j t * f t)‖ ≤ C :=
    fun j _ =>
      ⟨((hu_cont j).aestronglyMeasurable.mul hfm).const_mul _,
        (3 / 2 : ℝ) * ‖c j‖ * M, by positivity, by
        filter_upwards [hf] with t ht
        rw [norm_mul, norm_mul, norm_neg, show ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) by norm_num,
          norm_star, norm_mul]
        calc (3 / 2 : ℝ) * ‖c j‖ * (‖u j t‖ * ‖f t‖)
            ≤ (3 / 2 : ℝ) * ‖c j‖ * (1 * M) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (norm_chirpR _) ht (norm_nonneg _) zero_le_one)
                (by positivity)
          _ = (3 / 2 : ℝ) * ‖c j‖ * M := by rw [one_mul]⟩
  have hH3_cell : ∀ i ∈ Finset.range K, ∀ j ∈ Finset.range K,
      AEStronglyMeasurable
        (fun t => ((9 / 4 : ℂ) * star (c i) * c j) * (u i t * star (u j t))) volume ∧
      ∃ C, 0 ≤ C ∧ ∀ᵐ t ∂volume, ‖((9 / 4 : ℂ) * star (c i) * c j) * (u i t * star (u j t))‖ ≤ C :=
    fun i _ j _ =>
      ⟨((hu_cont i).mul (continuous_star.comp (hu_cont j))).aestronglyMeasurable.const_mul _,
        (9 / 4 : ℝ) * ‖c i‖ * ‖c j‖, by positivity, Eventually.of_forall fun t => by
        rw [norm_mul, norm_mul, norm_mul, show ‖(9 / 4 : ℂ)‖ = (9 / 4 : ℝ) by norm_num,
          norm_star, norm_mul, norm_star]
        calc (9 / 4 : ℝ) * ‖c i‖ * ‖c j‖ * (‖u i t‖ * ‖u j t‖)
            ≤ (9 / 4 : ℝ) * ‖c i‖ * ‖c j‖ * (1 * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (norm_chirpR _) (norm_chirpR _)
                (norm_nonneg _) zero_le_one) (by positivity)
          _ = (9 / 4 : ℝ) * ‖c i‖ * ‖c j‖ := by ring⟩
  have hH3_row : ∀ i ∈ Finset.range K,
      AEStronglyMeasurable (fun t => ∑ j ∈ Finset.range K,
        ((9 / 4 : ℂ) * star (c i) * c j) * (u i t * star (u j t))) volume ∧
      ∃ C, 0 ≤ C ∧ ∀ᵐ t ∂volume, ‖∑ j ∈ Finset.range K,
        ((9 / 4 : ℂ) * star (c i) * c j) * (u i t * star (u j t))‖ ≤ C := fun i hi =>
    ⟨Finset.aestronglyMeasurable_fun_sum _ fun j hj => (hH3_cell i hi j hj).1,
      ∑ j ∈ Finset.range K, (9 / 4 : ℝ) * ‖c i‖ * ‖c j‖, by positivity,
      Eventually.of_forall fun t => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_mul, norm_mul, norm_mul, show ‖(9 / 4 : ℂ)‖ = (9 / 4 : ℝ) by norm_num,
          norm_star, norm_mul, norm_star]
        calc (9 / 4 : ℝ) * ‖c i‖ * ‖c j‖ * (‖u i t‖ * ‖u j t‖)
            ≤ (9 / 4 : ℝ) * ‖c i‖ * ‖c j‖ * (1 * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (norm_chirpR _) (norm_chirpR _)
                (norm_nonneg _) zero_le_one) (by positivity)
          _ = (9 / 4 : ℝ) * ‖c i‖ * ‖c j‖ := by ring)⟩
  set B1 : ℝ := ∑ j ∈ Finset.range K, (3 / 2 : ℝ) * ‖c j‖ * M
  set B3 : ℝ := ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (9 / 4 : ℝ) * ‖c i‖ * ‖c j‖
  have hS1_m : AEStronglyMeasurable (fun t =>
      ∑ j ∈ Finset.range K, (-(3 / 2 : ℂ) * c j) * (star (f t) * star (u j t))) volume :=
    Finset.aestronglyMeasurable_fun_sum (Finset.range K) fun j hj => (hH1 j hj).1
  have hS2_m : AEStronglyMeasurable (fun t =>
      ∑ j ∈ Finset.range K, (-(3 / 2 : ℂ) * star (c j)) * (u j t * f t)) volume :=
    Finset.aestronglyMeasurable_fun_sum (Finset.range K) fun j hj => (hH2 j hj).1
  have hS3_m : AEStronglyMeasurable (fun t =>
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        ((9 / 4 : ℂ) * star (c i) * c j) * (u i t * star (u j t))) volume :=
    Finset.aestronglyMeasurable_fun_sum (Finset.range K) fun i hi => (hH3_row i hi).1
  have hS1_b : ∀ᵐ t ∂volume,
      ‖∑ j ∈ Finset.range K, (-(3 / 2 : ℂ) * c j) * (star (f t) * star (u j t))‖ ≤ B1 := by
    filter_upwards [hf] with t ht
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_mul, norm_neg, show ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) by norm_num,
      norm_mul, norm_star, norm_star]
    calc (3 / 2 : ℝ) * ‖c j‖ * (‖f t‖ * ‖u j t‖)
        ≤ (3 / 2 : ℝ) * ‖c j‖ * (M * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul ht (norm_chirpR _) (norm_nonneg _) hM)
            (by positivity)
      _ = (3 / 2 : ℝ) * ‖c j‖ * M := by rw [mul_one]
  have hS2_b : ∀ᵐ t ∂volume,
      ‖∑ j ∈ Finset.range K, (-(3 / 2 : ℂ) * star (c j)) * (u j t * f t)‖ ≤ B1 := by
    filter_upwards [hf] with t ht
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_mul, norm_neg, show ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) by norm_num,
      norm_star, norm_mul]
    calc (3 / 2 : ℝ) * ‖c j‖ * (‖u j t‖ * ‖f t‖)
        ≤ (3 / 2 : ℝ) * ‖c j‖ * (1 * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (norm_chirpR _) ht (norm_nonneg _) zero_le_one)
            (by positivity)
      _ = (3 / 2 : ℝ) * ‖c j‖ * M := by rw [one_mul]
  have hS3_b : ∀ᵐ t ∂volume,
      ‖∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        ((9 / 4 : ℂ) * star (c i) * c j) * (u i t * star (u j t))‖ ≤ B3 :=
    Eventually.of_forall fun t => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_mul, norm_mul, norm_mul, show ‖(9 / 4 : ℂ)‖ = (9 / 4 : ℝ) by norm_num,
          norm_star, norm_mul, norm_star]
        calc (9 / 4 : ℝ) * ‖c i‖ * ‖c j‖ * (‖u i t‖ * ‖u j t‖)
            ≤ (9 / 4 : ℝ) * ‖c i‖ * ‖c j‖ * (1 * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (norm_chirpR _) (norm_chirpR _)
                (norm_nonneg _) zero_le_one) (by positivity)
          _ = (9 / 4 : ℝ) * ‖c i‖ * ‖c j‖ := by ring))
  have hm01 : AEStronglyMeasurable (fun t => star (f t) * f t +
      ∑ j ∈ Finset.range K, (-(3 / 2 : ℂ) * c j) * (star (f t) * star (u j t))) volume :=
    hm_ff.add hS1_m
  have hm012 : AEStronglyMeasurable (fun t => star (f t) * f t +
      (∑ j ∈ Finset.range K, (-(3 / 2 : ℂ) * c j) * (star (f t) * star (u j t))) +
      ∑ j ∈ Finset.range K, (-(3 / 2 : ℂ) * star (c j)) * (u j t * f t)) volume :=
    hm01.add hS2_m
  have hval : banachLimR 𝒰 (fun t => star (w t) * w t) =
      banachLimR 𝒰 (fun t => star (f t) * f t) -
        (3 / 2 : ℂ) * ∑ j ∈ Finset.range K, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
    rw [show (fun t => star (w t) * w t) = _ from funext hexpand]
    rw [banachLimR_add 𝒰 (C1 := M ^ 2 + B1 + B1) (C2 := B3) (by positivity) (by positivity)
        hm012 hS3_m
        (by filter_upwards [hb_ff, hS1_b, hS2_b] with t h1 h2 h3
            calc ‖star (f t) * f t + _ + _‖ ≤ ‖star (f t) * f t + _‖ + ‖_‖ := norm_add_le _ _
              _ ≤ (M ^ 2 + B1) + B1 := add_le_add
                  ((norm_add_le _ _).trans (add_le_add h1 h2)) h3) hS3_b,
      banachLimR_add 𝒰 (C1 := M ^ 2 + B1) (C2 := B1) (by positivity) (by positivity)
        hm01 hS2_m
        (by filter_upwards [hb_ff, hS1_b] with t h1 h2
            exact (norm_add_le _ _).trans (add_le_add h1 h2)) hS2_b,
      banachLimR_add 𝒰 (sq_nonneg M) (by positivity) hm_ff hS1_m hb_ff hS1_b,
      banachLimR_sum 𝒰 _ _ hH1, banachLimR_sum 𝒰 _ _ hH2, banachLimR_sum 𝒰 _ _ hH3_row]
    have ht1 : ∑ j ∈ Finset.range K,
        banachLimR 𝒰 (fun t => (-(3 / 2 : ℂ) * c j) * (star (f t) * star (u j t))) =
        -(3 / 2 : ℂ) * ∑ j ∈ Finset.range K, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [banachLimR_smul 𝒰 _ hM (h := fun t => star (f t) * star (u j t))
        ((continuous_star.comp_aestronglyMeasurable hfm).mul
          (continuous_star.comp (hu_cont j)).aestronglyMeasurable)
        (by filter_upwards [hf] with t ht
            rw [norm_mul, norm_star, norm_star]
            exact (mul_le_mul ht (norm_chirpR _) (norm_nonneg _) hM).trans (by rw [mul_one]))]
      have hst : banachLimR 𝒰 (fun t => star (f t) * star (u j t)) = star (c j) := by
        have : (fun t => star (f t) * star (u j t)) = fun t => star (u j t * f t) := by
          ext t; rw [star_mul]
        rw [this, banachLimR_conj 𝒰 hM (h := fun t => u j t * f t)
          ((hu_cont j).aestronglyMeasurable.mul hfm)
          (by filter_upwards [hf] with t ht
              rw [norm_mul]
              exact (mul_le_mul (norm_chirpR _) ht (norm_nonneg _) zero_le_one).trans
                (by rw [one_mul]))]
      rw [hst, show (-(3 / 2 : ℂ) * c j) * star (c j) = -(3 / 2 : ℂ) * (c j * star (c j)) by ring,
        Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have ht2 : ∑ j ∈ Finset.range K,
        banachLimR 𝒰 (fun t => (-(3 / 2 : ℂ) * star (c j)) * (u j t * f t)) =
        -(3 / 2 : ℂ) * ∑ j ∈ Finset.range K, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [banachLimR_smul 𝒰 _ hM (h := fun t => u j t * f t)
        ((hu_cont j).aestronglyMeasurable.mul hfm)
        (by filter_upwards [hf] with t ht
            rw [norm_mul]
            exact (mul_le_mul (norm_chirpR _) ht (norm_nonneg _) zero_le_one).trans
              (by rw [one_mul])),
        show (-(3 / 2 : ℂ) * star (c j)) * c j = -(3 / 2 : ℂ) * (star (c j) * c j) by ring,
        Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have ht3 : ∑ i ∈ Finset.range K, banachLimR 𝒰 (fun t => ∑ j ∈ Finset.range K,
          ((9 / 4 : ℂ) * star (c i) * c j) * (u i t * star (u j t))) =
        (3 / 2 : ℂ) * ∑ i ∈ Finset.range K, ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [banachLimR_sum 𝒰 _ _ (hH3_cell i hi)]
      have hterm : ∀ j ∈ Finset.range K,
          banachLimR 𝒰 (fun t => ((9 / 4 : ℂ) * star (c i) * c j) * (u i t * star (u j t))) =
          if i = j then (3 / 2 : ℂ) * ((‖c i‖ ^ 2 : ℝ) : ℂ) else 0 := fun j _ => by
        rw [banachLimR_smul 𝒰 _ zero_le_one (h := fun t => u i t * star (u j t))
          ((hu_cont i).mul (continuous_star.comp (hu_cont j))).aestronglyMeasurable
          (Eventually.of_forall fun t => by
            rw [norm_mul, norm_star]
            exact (mul_le_mul (norm_chirpR _) (norm_chirpR _) (norm_nonneg _) zero_le_one).trans
              (by rw [one_mul])), hu_ortho i j]
        split_ifs with hij
        · subst hij
          rw [show ((9 / 4 : ℂ) * star (c i) * c i) * (2 / 3 : ℂ) =
            (3 / 2 : ℂ) * (star (c i) * c i) by ring, Complex.star_def, Complex.conj_mul',
            Complex.ofReal_pow]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (Finset.range K) i, if_pos hi]
    rw [ht1, ht2, ht3]; ring
  rw [hval, Complex.sub_re] at hpos
  have hre32 : ((3 / 2 : ℂ) * ∑ j ∈ Finset.range K, ((‖c j‖ ^ 2 : ℝ) : ℂ)).re =
      (3 / 2 : ℝ) * ∑ j ∈ Finset.range K, ‖c j‖ ^ 2 := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    simp only [Complex.ofReal_re]
  rw [hre32] at hpos
  have hff : (banachLimR 𝒰 (fun t => star (f t) * f t)).re ≤ M ^ 2 :=
    (Complex.re_le_norm _).trans (norm_banachLimR_le 𝒰 (sq_nonneg M) hm_ff hb_ff)
  linarith

lemma part3b_connected_R :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (μ : Measure G) (_ : μ.IsHaarMeasure) (_ : μ.Regular)
      (n : StrongDual ℂ (Lp ℂ ⊤ μ)),
        ConnectedSpace G ∧ ¬ CompactSpace G ∧ n ≠ 0 ∧ HasC0Orbit μ n := by
  classical
  let : MeasurableSpace (Multiplicative ℝ) := borel (Multiplicative ℝ)
  let : BorelSpace (Multiplicative ℝ) := ⟨rfl⟩
  let μ : Measure (Multiplicative ℝ) := Measure.haar
  have hcont_toAdd : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ) := continuous_id
  have hcont_ofAdd : Continuous (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) := continuous_id
  have hconn : ConnectedSpace (Multiplicative ℝ) := inferInstanceAs (ConnectedSpace ℝ)
  have hnc : ¬ CompactSpace (Multiplicative ℝ) := by
    intro hcomp
    have hK : IsCompact (Set.univ : Set ℝ) :=
      (isCompact_univ : IsCompact (Set.univ : Set (Multiplicative ℝ))).image hcont_toAdd
        |>.of_isClosed_subset isClosed_univ
          (by rintro x _; exact ⟨Multiplicative.ofAdd x, trivial, rfl⟩)
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    have hmem : (|R| + 1 : ℝ) ∈ Metric.closedBall (0 : ℝ) R := hR (Set.mem_univ _)
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < |R| + 1)] at hmem
    linarith [le_abs_self R]
  -- Equivalence of null sets between μ on Multiplicative ℝ and volume on ℝ via Haar uniqueness
  have hmap_inv :
      (Measure.map (Multiplicative.toAdd : Multiplicative ℝ → ℝ) μ).IsAddLeftInvariant := by
    refine ⟨fun a => ?_⟩
    rw [Measure.map_map (continuous_const_add a).measurable hcont_toAdd.measurable]
    have hcomp : ((fun x : ℝ => a + x) ∘ (Multiplicative.toAdd : Multiplicative ℝ → ℝ)) =
        Multiplicative.toAdd ∘ (fun y : Multiplicative ℝ => Multiplicative.ofAdd a * y) := by
      ext y; simp
    rw [hcomp, ← Measure.map_map hcont_toAdd.measurable
      (continuous_const_mul (Multiplicative.ofAdd a)).measurable,
      (measurePreserving_mul_left μ (Multiplicative.ofAdd a)).map_eq]
  have hmap_fin : IsFiniteMeasureOnCompacts
      (Measure.map (Multiplicative.toAdd : Multiplicative ℝ → ℝ) μ) := by
    refine ⟨fun K hK => ?_⟩
    rw [Measure.map_apply hcont_toAdd.measurable hK.isClosed.measurableSet]
    have hK' : IsCompact ((Multiplicative.toAdd : Multiplicative ℝ → ℝ) ⁻¹' K) := by
      have heq : (Multiplicative.toAdd : Multiplicative ℝ → ℝ) ⁻¹' K =
          Multiplicative.ofAdd '' K := by ext y; simp
      rw [heq]; exact hK.image hcont_ofAdd
    exact hK'.measure_lt_top
  have hsmul := Measure.isAddLeftInvariant_eq_smul
    (Measure.map (Multiplicative.toAdd : Multiplicative ℝ → ℝ) μ) (volume : Measure ℝ)
  set cFactor := (Measure.map (Multiplicative.toAdd : Multiplicative ℝ → ℝ) μ).addHaarScalarFactor
    (volume : Measure ℝ)
  have hc0 : cFactor ≠ 0 := by
    intro h0
    have h1 : (Measure.map (Multiplicative.toAdd : Multiplicative ℝ → ℝ) μ) Set.univ = 0 := by
      rw [hsmul, h0, zero_smul]
      simp
    rw [Measure.map_apply hcont_toAdd.measurable MeasurableSet.univ, Set.preimage_univ] at h1
    exact (isOpen_univ.measure_pos μ ⟨1, trivial⟩).ne' h1
  have hqmp :
      Measure.QuasiMeasurePreserving (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) volume μ := by
    refine ⟨hcont_ofAdd.measurable, ?_⟩
    refine Measure.AbsolutelyContinuous.mk fun s hs hμs => ?_
    have hpre : (Measure.map (Multiplicative.toAdd : Multiplicative ℝ → ℝ) μ)
        (Multiplicative.ofAdd ⁻¹' s) = μ s := by
      rw [Measure.map_apply hcont_toAdd.measurable (hcont_ofAdd.measurable hs)]
      exact congrArg μ (by ext y; simp)
    rw [hsmul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, hμs] at hpre
    have hvol0 : volume (Multiplicative.ofAdd ⁻¹' s) = 0 := by
      rcases mul_eq_zero.mp hpre with hc | hv
      · exact absurd (ENNReal.coe_eq_zero.mp hc) hc0
      · exact hv
    rwa [Measure.map_apply hcont_ofAdd.measurable hs]
  obtain ⟨𝒰, h𝒰⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  let pull (f : Lp ℂ ⊤ μ) (t : ℝ) : ℂ := (f : Multiplicative ℝ → ℂ) (Multiplicative.ofAdd t)
  have hpull_meas : ∀ f : Lp ℂ ⊤ μ, AEStronglyMeasurable (pull f) volume := fun f =>
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hqmp
  have hpull_bound : ∀ f : Lp ℂ ⊤ μ, ∀ᵐ t ∂volume, ‖pull f t‖ ≤ ‖f‖ := fun f =>
    hqmp.ae (ae_norm_le_lp_norm f)
  let L : Lp ℂ ⊤ μ →ₗ[ℂ] ℂ :=
    { toFun := fun f => banachLimR 𝒰 (fun t => chirpR t * pull f t)
      map_add' := fun f1 f2 => by
        have h1 : (fun t => chirpR t * pull (f1 + f2) t) =ᵐ[volume]
            fun t => chirpR t * pull f1 t + chirpR t * pull f2 t := by
          filter_upwards [hqmp.ae (Lp.coeFn_add f1 f2)] with t ht
          simp only [pull, ht, Pi.add_apply, mul_add]
        rw [banachLimR_congr_ae 𝒰 h1]
        exact banachLimR_add 𝒰 (norm_nonneg f1) (norm_nonneg f2)
          (continuous_chirpR.aestronglyMeasurable.mul (hpull_meas f1))
          (continuous_chirpR.aestronglyMeasurable.mul (hpull_meas f2))
          (by filter_upwards [hpull_bound f1] with t ht
              rw [norm_mul]
              exact (mul_le_mul (norm_chirpR t) ht (norm_nonneg _) zero_le_one).trans
                (by rw [one_mul]))
          (by filter_upwards [hpull_bound f2] with t ht
              rw [norm_mul]
              exact (mul_le_mul (norm_chirpR t) ht (norm_nonneg _) zero_le_one).trans
                (by rw [one_mul]))
      map_smul' := fun c f => by
        have h1 : (fun t => chirpR t * pull (c • f) t) =ᵐ[volume]
            fun t => c * (chirpR t * pull f t) := by
          filter_upwards [hqmp.ae (Lp.coeFn_smul c f)] with t ht
          simp only [pull, ht, Pi.smul_apply, smul_eq_mul]; ring
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [banachLimR_congr_ae 𝒰 h1]
        exact banachLimR_smul 𝒰 c (norm_nonneg f)
          (continuous_chirpR.aestronglyMeasurable.mul (hpull_meas f))
          (by filter_upwards [hpull_bound f] with t ht
              rw [norm_mul]
              exact (mul_le_mul (norm_chirpR t) ht (norm_nonneg _) zero_le_one).trans
                (by rw [one_mul])) }
  let n : StrongDual ℂ (Lp ℂ ⊤ μ) :=
    L.mkContinuous 1 (fun f => by
      change ‖banachLimR 𝒰 (fun t => chirpR t * pull f t)‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact norm_banachLimR_le 𝒰 (norm_nonneg f)
        (continuous_chirpR.aestronglyMeasurable.mul (hpull_meas f))
        (by filter_upwards [hpull_bound f] with t ht
            rw [norm_mul]
            exact (mul_le_mul (norm_chirpR t) ht (norm_nonneg _) zero_le_one).trans
              (by rw [one_mul])))
  have hn_ne : n ≠ 0 := by
    intro h0
    have hmem : MemLp (fun z : Multiplicative ℝ => star (chirpR (Multiplicative.toAdd z))) ⊤ μ :=
      memLp_top_of_bound
        ((Complex.continuous_conj.comp (continuous_chirpR.comp hcont_toAdd)).aestronglyMeasurable) 1
        (Eventually.of_forall fun z => by
          rw [Complex.star_def, Complex.norm_conj]; exact norm_chirpR _)
    let f0 : Lp ℂ ⊤ μ := hmem.toLp _
    have hf0_ae : (f0 : Multiplicative ℝ → ℂ) =ᵐ[μ]
        fun z => star (chirpR (Multiplicative.toAdd z)) := hmem.coeFn_toLp
    have hnf0 : n f0 = (2 / 3 : ℂ) := by
      change banachLimR 𝒰 (fun t => chirpR t * pull f0 t) = (2 / 3 : ℂ)
      have hae : (fun t => chirpR t * pull f0 t) =ᵐ[volume]
          fun t => star (chirpR t) * chirpR t := by
        filter_upwards [hqmp.ae hf0_ae] with t ht
        simp only [pull, ht, toAdd_ofAdd, mul_comm]
      rw [banachLimR_congr_ae 𝒰 hae, chirpR_diag 𝒰 h𝒰]
    rw [h0] at hnf0
    norm_num at hnf0
  have hpsi_eq : ∀ (f : Lp ℂ ⊤ μ) (x : Multiplicative ℝ),
      psi μ n f x = banachLimR 𝒰 (fun t => chirpR (t - Multiplicative.toAdd x) * pull f t) :=
    fun f x => by
      change banachLimR 𝒰 (fun t => chirpR t * pull (leftTranslateLinf μ x f) t) = _
      have hae : (fun t => chirpR t * pull (leftTranslateLinf μ x f) t) =ᵐ[volume]
          fun t => chirpR t * pull f (Multiplicative.toAdd x + t) := by
        filter_upwards [hqmp.ae (coeFn_leftTranslateLinf μ x f)] with t ht
        simp only [pull, ht, ofAdd_add, ofAdd_toAdd]
      rw [banachLimR_congr_ae 𝒰 hae]
      have hsh := banachLimR_shift 𝒰 h𝒰 (-Multiplicative.toAdd x) (norm_nonneg f)
        (h := fun t => chirpR t * pull f (Multiplicative.toAdd x + t))
        (continuous_chirpR.aestronglyMeasurable.mul
          ((hpull_meas f).comp_measurePreserving
            (measurePreserving_add_left (volume : Measure ℝ) (Multiplicative.toAdd x))))
        (by
          have hn := (measurePreserving_add_left (volume : Measure ℝ)
            (Multiplicative.toAdd x)).quasiMeasurePreserving.ae (hpull_bound f)
          filter_upwards [hn] with t ht
          rw [norm_mul]
          exact (mul_le_mul (norm_chirpR t) ht (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
      rw [← hsh]
      congr 1; ext t; simp [sub_eq_add_neg, add_comm, add_left_comm]
  have hpsi_cont : ∀ f : Lp ℂ ⊤ μ, Continuous (psi μ n f) := fun f => by
    rw [continuous_iff_continuousAt]
    intro x0
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    set ax0 : ℝ := Multiplicative.toAdd x0
    have hopen : IsOpen ((Multiplicative.toAdd : Multiplicative ℝ → ℝ) ⁻¹'
        Metric.ball ax0 (ε / (2 * ‖f‖ + 1))) :=
      Metric.isOpen_ball.preimage hcont_toAdd
    have hmem0 : x0 ∈ (Multiplicative.toAdd : Multiplicative ℝ → ℝ) ⁻¹'
        Metric.ball ax0 (ε / (2 * ‖f‖ + 1)) :=
      Metric.mem_ball_self (by positivity)
    refine Filter.eventually_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hmem0, fun x hx => ?_⟩
    rw [dist_eq_norm, hpsi_eq f x, hpsi_eq f x0]
    set ax : ℝ := Multiplicative.toAdd x
    have hm1 : AEStronglyMeasurable (fun t => chirpR (t - ax) * pull f t) volume :=
      (continuous_chirpR.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
        (hpull_meas f)
    have hm2 : AEStronglyMeasurable (fun t => chirpR (t - ax0) * pull f t) volume :=
      (continuous_chirpR.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
        (hpull_meas f)
    have hb1 : ∀ᵐ t ∂volume, ‖chirpR (t - ax) * pull f t‖ ≤ ‖f‖ := by
      filter_upwards [hpull_bound f] with t ht
      rw [norm_mul]
      exact (mul_le_mul (norm_chirpR _) ht (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hb2 : ∀ᵐ t ∂volume, ‖chirpR (t - ax0) * pull f t‖ ≤ ‖f‖ := by
      filter_upwards [hpull_bound f] with t ht
      rw [norm_mul]
      exact (mul_le_mul (norm_chirpR _) ht (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hsub : banachLimR 𝒰 (fun t => chirpR (t - ax) * pull f t) -
        banachLimR 𝒰 (fun t => chirpR (t - ax0) * pull f t) =
        banachLimR 𝒰 (fun t => (chirpR (t - ax) - chirpR (t - ax0)) * pull f t) := by
      have hm2_neg : AEStronglyMeasurable (fun t => -(chirpR (t - ax0) * pull f t)) volume :=
        hm2.neg
      have hneg := banachLimR_smul 𝒰 (-1 : ℂ) (norm_nonneg f) hm2 hb2
      have hadd := banachLimR_add 𝒰 (norm_nonneg f) (norm_nonneg f) hm1 hm2_neg hb1
        (by simpa using hb2)
      rw [sub_eq_add_neg,
        show -banachLimR 𝒰 _ = banachLimR 𝒰 (fun t => -(chirpR (t - ax0) * pull f t))
        by simpa using hneg.symm, ← hadd]
      congr 1; ext t; ring
    rw [hsub]
    have hle : ‖banachLimR 𝒰 (fun t => (chirpR (t - ax) - chirpR (t - ax0)) * pull f t)‖ ≤
        (2 * |ax - ax0|) * ‖f‖ := by
      refine norm_banachLimR_le 𝒰 (by positivity)
        (((continuous_chirpR.comp (continuous_id.sub continuous_const)).sub
          (continuous_chirpR.comp (continuous_id.sub continuous_const))).aestronglyMeasurable.mul
          (hpull_meas f)) ?_
      filter_upwards [hpull_bound f] with t ht
      rw [norm_mul]
      have hlip : ‖chirpR (t - ax) - chirpR (t - ax0)‖ ≤ 2 * |ax - ax0| := by
        have h := chirpR_lip (t - ax) (t - ax0)
        rw [show (t - ax) - (t - ax0) = -(ax - ax0) by ring, abs_neg] at h
        exact h
      exact mul_le_mul hlip ht (norm_nonneg _) (by positivity)
    have hdx : |ax - ax0| < ε / (2 * ‖f‖ + 1) := by
      simpa [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, ax, ax0] using hx
    calc ‖banachLimR 𝒰 _‖ ≤ (2 * |ax - ax0|) * ‖f‖ := hle
      _ ≤ (2 * ‖f‖ + 1) * |ax - ax0| := by nlinarith [abs_nonneg (ax - ax0)]
      _ < (2 * ‖f‖ + 1) * (ε / (2 * ‖f‖ + 1)) := mul_lt_mul_of_pos_left hdx (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hpsi_tend : ∀ f : Lp ℂ ⊤ μ, Tendsto (psi μ n f) (cocompact (Multiplicative ℝ)) (𝓝 0) := by
    intro f
    by_contra hnot
    rw [Metric.tendsto_nhds] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hnot_ev⟩ := hnot
    have hex_large : ∀ R : ℝ, ∃ x : ℝ, R < |x| ∧ ε ≤ ‖psi μ n f (Multiplicative.ofAdd x)‖ := by
      intro R
      have hK : IsCompact (Multiplicative.ofAdd '' Set.Icc (-max R 0) (max R 0)) :=
        (isCompact_Icc (a := -max R 0) (b := max R 0)).image hcont_ofAdd
      have hmem : (Multiplicative.ofAdd '' Set.Icc (-max R 0) (max R 0))ᶜ ∈
          cocompact (Multiplicative ℝ) := Filter.hasBasis_cocompact.mem_of_mem hK
      by_contra hall
      push Not at hall
      apply hnot_ev
      refine Filter.mem_of_superset hmem fun z hz => ?_
      have hgt : max R 0 < |Multiplicative.toAdd z| := by
        by_contra hle
        rw [not_lt, abs_le] at hle
        exact hz ⟨Multiplicative.toAdd z, hle, ofAdd_toAdd z⟩
      have hlt := hall (Multiplicative.toAdd z) (lt_of_le_of_lt (le_max_left R 0) hgt)
      simpa [dist_zero_right] using hlt
    let stepX (r : ℝ) : ℝ := Classical.choose (hex_large (|r| + 4))
    let xSeq : ℕ → ℝ := Nat.rec (Classical.choose (hex_large 0)) fun _ prev => stepX prev
    have hx_norm : ∀ j : ℕ, ε ≤ ‖psi μ n f (Multiplicative.ofAdd (xSeq j))‖ := fun j => by
      cases j with
      | zero => exact (Classical.choose_spec (hex_large 0)).2
      | succ k => exact (Classical.choose_spec (hex_large (|xSeq k| + 4))).2
    have hx_grow : ∀ j : ℕ, |xSeq j| + 4 < |xSeq (j + 1)| := fun j =>
      (Classical.choose_spec (hex_large (|xSeq j| + 4))).1
    have hx_sep_lt : ∀ {i j : ℕ}, i < j → 4 ≤ |xSeq i - xSeq j| := by
      intro i j hij
      have hge : |xSeq i| + 4 ≤ |xSeq j| := by
        induction hij with
        | refl => exact (hx_grow i).le
        | @step k _ ih => linarith [hx_grow k]
      have hrev : |xSeq j| - |xSeq i| ≤ |xSeq i - xSeq j| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (xSeq j) (xSeq i)
      linarith
    have hx_sep : ∀ i j : ℕ, i ≠ j → 4 ≤ |xSeq i - xSeq j| := fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact hx_sep_lt h
      · rw [abs_sub_comm]; exact hx_sep_lt h
    obtain ⟨K, hK⟩ := exists_nat_gt ((2 / 3 : ℝ) * ‖f‖ ^ 2 / ε ^ 2)
    have h1 : (K : ℝ) * ε ^ 2 ≤
        ∑ j ∈ Finset.range K, ‖banachLimR 𝒰 (fun t => chirpR (t - xSeq j) * pull f t)‖ ^ 2 := by
      calc (K : ℝ) * ε ^ 2 = ∑ _j ∈ Finset.range K, ε ^ 2 := by simp
        _ ≤ ∑ j ∈ Finset.range K,
            ‖banachLimR 𝒰 (fun t => chirpR (t - xSeq j) * pull f t)‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hpsi_j : psi μ n f (Multiplicative.ofAdd (xSeq j)) =
              banachLimR 𝒰 (fun t => chirpR (t - xSeq j) * pull f t) := by
            simpa [toAdd_ofAdd] using hpsi_eq f (Multiplicative.ofAdd (xSeq j))
          rw [← hpsi_j]
          exact pow_le_pow_left₀ hε.le (hx_norm j) 2
    have h2 := chirpR_bessel 𝒰 h𝒰 (pull f) ‖f‖ (norm_nonneg _) (hpull_meas f) (hpull_bound f)
      K xSeq hx_sep
    have hlt : (2 / 3 : ℝ) * ‖f‖ ^ 2 < (K : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hK
    linarith
  exact ⟨Multiplicative ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    inferInstance, inferInstance, μ, inferInstance, inferInstance, n,
    hconn, hnc, hn_ne, fun f => ⟨hpsi_cont f, hpsi_tend f⟩⟩

end MO162640Proof

theorem OMA.solution : type_of% @OMA.S_mo_162640.main :=
  ⟨fun _ _ _ _ _ _ _ _ μ _ hnc n hn =>
    ⟨MO162640Proof.part1a_character μ hnc n hn,
     MO162640Proof.part1b_positive μ hnc n hn,
     MO162640Proof.part1c_c0_perp μ hnc n hn,
     fun hreg hl1 => MO162640Proof.part1d_l1_zero μ hreg hnc n hn hl1⟩,
   fun _ _ _ _ _ _ _ _ μ _ hreg φ => MO162640Proof.part2a_compact_l1 μ hreg φ,
   MO162640Proof.part2b_circle_non_l1,
   MO162640Proof.part3a_discrete_Z,
   MO162640Proof.part3b_connected_R⟩
