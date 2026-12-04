import OMAStatements.S_mo_458180

open Filter Topology OMA.S_mo_458180

private abbrev C0 := ZeroAtInftyContinuousMap ℕ ℂ

private lemma tendsto_cocompact_iff_atTop {α : Type*} [TopologicalSpace α] {f : ℕ → α} {l : Filter α} :
    Tendsto f (cocompact ℕ) l ↔ Tendsto f atTop l := by
  rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]

private def mkC0 (f : ℕ → ℂ) (hf : Tendsto f atTop (nhds 0)) : C0 :=
  ⟨⟨f, continuous_of_discreteTopology⟩, tendsto_cocompact_iff_atTop.mpr hf⟩

private lemma c0_selfAdjoint_iff (a : C0) :
    IsSelfAdjoint a ↔ ∀ n : ℕ, (a n).im = 0 := by
  constructor
  · intro ha n
    have hn : star (a n) = a n := congrArg (fun x : C0 => x n) ha
    have him := congrArg Complex.im hn
    simp at him
    linarith
  · intro h
    ext n
    apply Complex.ext
    · simp
    · simp [h n]

private lemma c0_re_eq (a : C0) (ha : IsSelfAdjoint a) (n : ℕ) :
    a n = ((a n).re : ℂ) := by
  have him : (a n).im = 0 := (c0_selfAdjoint_iff a).mp ha n
  exact Complex.ext (by simp) (by simp [him])

private lemma c0_le_imp {a b : C0} (h : LE' a b) (n : ℕ) :
    (a n).re ≤ (b n).re := by
  obtain ⟨z, hz⟩ := h
  have hn : b n - a n = star (z n) * z n := congrArg (fun x : C0 => x n) hz
  have hre := congrArg Complex.re hn
  simp only [Complex.sub_re, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add] at hre
  nlinarith

private lemma c0_le_of_re {a b : C0} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (hle : ∀ n : ℕ, (a n).re ≤ (b n).re) : LE' a b := by
  have hdiff : Tendsto (fun n : ℕ => b n - a n) atTop (nhds 0) :=
    tendsto_cocompact_iff_atTop.mp (b - a).zero_at_infty'
  have hre_t : Tendsto (fun n : ℕ => (b n).re - (a n).re) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp hdiff
  have hsqrt_t : Tendsto (fun n : ℕ => Real.sqrt ((b n).re - (a n).re)) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hre_t
  have hz_t : Tendsto (fun n : ℕ => (Real.sqrt ((b n).re - (a n).re) : ℂ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hsqrt_t
  refine ⟨mkC0 (fun n => (Real.sqrt ((b n).re - (a n).re) : ℂ)) hz_t, ?_⟩
  ext n
  apply Complex.ext
  · have hnn : 0 ≤ (b n).re - (a n).re := sub_nonneg.mpr (hle n)
    change (b n - a n).re = (star ((Real.sqrt ((b n).re - (a n).re) : ℂ)) *
      (Real.sqrt ((b n).re - (a n).re) : ℂ)).re
    simp only [Complex.sub_re, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hnn, Complex.ofReal_re]
  · have hia : (a n).im = 0 := (c0_selfAdjoint_iff a).mp ha n
    have hib : (b n).im = 0 := (c0_selfAdjoint_iff b).mp hb n
    change (b n - a n).im = (star ((Real.sqrt ((b n).re - (a n).re) : ℂ)) *
      (Real.sqrt ((b n).re - (a n).re) : ℂ)).im
    simp [hia, hib]

private lemma propStar_C0 : PropStar C0 := by
  intro ι _ _ hne f b hf hb hmono hle
  haveI : Nonempty ι := hne
  obtain ⟨i₀⟩ := hne
  have hbdd : ∀ n : ℕ, BddAbove (Set.range fun i : ι => (f i n).re) := fun n =>
    ⟨(b n).re, by rintro _ ⟨i, rfl⟩; exact c0_le_imp (hle i) n⟩
  let sRe : ℕ → ℝ := fun n => ⨆ i : ι, (f i n).re
  have hlower : ∀ i n, (f i n).re ≤ sRe n := fun i n => le_ciSup (hbdd n) i
  have hupper : ∀ n, sRe n ≤ (b n).re := fun n => ciSup_le fun i => c0_le_imp (hle i) n
  have hs_t : Tendsto (fun n : ℕ => (sRe n : ℂ)) atTop (nhds 0) := by
    have hf0 : Tendsto (fun n : ℕ => (f i₀ n).re) atTop (nhds 0) := by
      simpa [Function.comp_def] using
        (Complex.continuous_re.tendsto 0).comp (tendsto_cocompact_iff_atTop.mp (f i₀).zero_at_infty')
    have hb0 : Tendsto (fun n : ℕ => (b n).re) atTop (nhds 0) := by
      simpa [Function.comp_def] using
        (Complex.continuous_re.tendsto 0).comp (tendsto_cocompact_iff_atTop.mp b.zero_at_infty')
    have hsRe0 : Tendsto sRe atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hf0 hb0 (hlower i₀) hupper
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hsRe0
  let s : C0 := mkC0 (fun n => (sRe n : ℂ)) hs_t
  have hs_sa : IsSelfAdjoint s := (c0_selfAdjoint_iff s).mpr fun n => by simp [s, mkC0]
  refine ⟨s, hs_sa, ?_, ?_⟩
  · intro i
    exact c0_le_of_re (hf i) hs_sa fun n => by simpa [s, mkC0] using hlower i n
  · intro t ht hft
    exact c0_le_of_re hs_sa ht fun n => by
      simpa [s, mkC0] using ciSup_le fun i => c0_le_imp (hft i) n

private noncomputable def evN (n : ℕ) (x : Unitization ℂ C0) : ℂ := x.fst + x.snd n

private lemma evN_sub (n : ℕ) (x y : Unitization ℂ C0) :
    evN n (y - x) = evN n y - evN n x := by
  simp only [evN, sub_eq_add_neg, Unitization.fst_add, Unitization.snd_add,
    Unitization.fst_neg, Unitization.snd_neg, ZeroAtInftyContinuousMap.coe_add,
    ZeroAtInftyContinuousMap.coe_neg, Pi.add_apply, Pi.neg_apply]
  ring

private lemma evN_star_mul_self (n : ℕ) (z : Unitization ℂ C0) :
    evN n (star z * z) = star (evN n z) * evN n z := by
  simp only [evN, Unitization.fst_mul, Unitization.snd_mul, Unitization.fst_star,
    Unitization.snd_star, ZeroAtInftyContinuousMap.coe_add, ZeroAtInftyContinuousMap.coe_smul,
    ZeroAtInftyContinuousMap.coe_mul, ZeroAtInftyContinuousMap.coe_star,
    Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.star_apply, smul_eq_mul, star_add]
  ring

private lemma unit_fst_sub (x y : Unitization ℂ C0) : (x - y).fst = x.fst - y.fst := by
  rw [sub_eq_add_neg, Unitization.fst_add, Unitization.fst_neg, sub_eq_add_neg]

private lemma unit_snd_sub (x y : Unitization ℂ C0) : (x - y).snd = x.snd - y.snd := by
  rw [sub_eq_add_neg, Unitization.snd_add, Unitization.snd_neg, sub_eq_add_neg]

private lemma unit_le_evN {x y : Unitization ℂ C0} (h : LE' x y) (n : ℕ) :
    (evN n x).re ≤ (evN n y).re := by
  obtain ⟨z, hz⟩ := h
  have hn : evN n (y - x) = evN n (star z * z) := congrArg (evN n) hz
  rw [evN_sub, evN_star_mul_self] at hn
  have hre := congrArg Complex.re hn
  simp only [Complex.sub_re, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add] at hre
  nlinarith

private lemma unit_selfAdjoint_iff (x : Unitization ℂ C0) :
    IsSelfAdjoint x ↔ x.fst.im = 0 ∧ ∀ n : ℕ, (x.snd n).im = 0 := by
  constructor
  · intro hx
    have hfst : star x.fst = x.fst := by
      have := congrArg (fun u : Unitization ℂ C0 => u.fst) hx
      rwa [Unitization.fst_star] at this
    have hsnd : star x.snd = x.snd := by
      have := congrArg (fun u : Unitization ℂ C0 => u.snd) hx
      rwa [Unitization.snd_star] at this
    have h1 := congrArg Complex.im hfst
    simp at h1
    exact ⟨by linarith, (c0_selfAdjoint_iff x.snd).mp hsnd⟩
  · rintro ⟨hfst, hsnd⟩
    apply Unitization.ext
    · rw [Unitization.fst_star]
      exact Complex.ext (by simp) (by simp [hfst])
    · rw [Unitization.snd_star]
      exact (c0_selfAdjoint_iff x.snd).mpr hsnd

private lemma unit_le_of_ev {x y : Unitization ℂ C0}
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    (hinf : x.fst.re ≤ y.fst.re) (hpt : ∀ n : ℕ, (evN n x).re ≤ (evN n y).re) :
    LE' x y := by
  set dInf : ℝ := y.fst.re - x.fst.re
  have hdInf : 0 ≤ dInf := sub_nonneg.mpr hinf
  set rInf : ℝ := Real.sqrt dInf
  let d : ℕ → ℝ := fun n => (evN n y).re - (evN n x).re
  have hd : ∀ n, 0 ≤ d n := fun n => sub_nonneg.mpr (hpt n)
  let r : ℕ → ℝ := fun n => Real.sqrt (d n)
  have hd_t : Tendsto d atTop (nhds dInf) := by
    have hdiff : Tendsto (fun n : ℕ => y.snd n - x.snd n) atTop (nhds 0) :=
      tendsto_cocompact_iff_atTop.mp (y.snd - x.snd).zero_at_infty'
    have hre : Tendsto (fun n : ℕ => (y.snd n).re - (x.snd n).re) atTop (nhds 0) := by
      simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp hdiff
    have heq : d = fun n => dInf + ((y.snd n).re - (x.snd n).re) := by
      ext n; simp [d, dInf, evN]; ring
    rw [heq]
    simpa using hre.const_add dInf
  have hr_t : Tendsto (fun n => ((r n - rInf : ℝ) : ℂ)) atTop (nhds 0) := by
    have h1 : Tendsto r atTop (nhds rInf) := (Real.continuous_sqrt.tendsto dInf).comp hd_t
    have h2 : Tendsto (fun n => r n - rInf) atTop (nhds 0) := by
      simpa using h1.sub_const rInf
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h2
  let z : Unitization ℂ C0 :=
    Unitization.inl (rInf : ℂ) + (mkC0 (fun n => ((r n - rInf : ℝ) : ℂ)) hr_t : Unitization ℂ C0)
  refine ⟨z, ?_⟩
  have hxf := (unit_selfAdjoint_iff x).mp hx
  have hyf := (unit_selfAdjoint_iff y).mp hy
  apply Unitization.ext
  · have hzf : z.fst = (rInf : ℂ) := by simp [z]
    rw [unit_fst_sub, Unitization.fst_mul, Unitization.fst_star, hzf]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Complex.ofReal_re, rInf, Real.mul_self_sqrt hdInf, dInf]
    · simp [hxf.1, hyf.1]
  · ext n
    apply Complex.ext
    · have hev : evN n (star z * z) = ((d n : ℝ) : ℂ) := by
        rw [evN_star_mul_self]
        have hz_ev : evN n z = (r n : ℂ) := by
          simp only [evN, z, Unitization.fst_add, Unitization.snd_add, Unitization.fst_inl,
            Unitization.snd_inl, Unitization.fst_inr, Unitization.snd_inr, add_zero, zero_add,
            mkC0, ZeroAtInftyContinuousMap.coe_mk]
          change (rInf : ℂ) + ((r n - rInf : ℝ) : ℂ) = (r n : ℂ)
          norm_cast
          ring
        rw [hz_ev]
        simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, r,
          Real.mul_self_sqrt (hd n)]
      have hre_ev := congrArg Complex.re hev
      have hfst_eq : (star z * z).fst.re = dInf := by
        have hzf : z.fst = (rInf : ℂ) := by simp [z]
        rw [Unitization.fst_mul, Unitization.fst_star, hzf]
        simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Complex.ofReal_re, rInf, Real.mul_self_sqrt hdInf]
      simp only [evN, Complex.add_re, Complex.ofReal_re] at hre_ev
      rw [unit_snd_sub]
      simp only [ZeroAtInftyContinuousMap.coe_sub, Pi.sub_apply, Complex.sub_re]
      simp only [d, dInf, evN, Complex.add_re] at hre_ev hfst_eq
      linarith
    · have hzf : z.fst = (rInf : ℂ) := by simp [z]
      have hzs : z.snd n = ((r n - rInf : ℝ) : ℂ) := by simp [z, mkC0]
      rw [unit_snd_sub]
      simp only [Unitization.snd_mul, Unitization.snd_star,
        Unitization.fst_star, hzf, hzs, ZeroAtInftyContinuousMap.coe_sub,
        ZeroAtInftyContinuousMap.coe_add, ZeroAtInftyContinuousMap.coe_smul,
        ZeroAtInftyContinuousMap.coe_mul, ZeroAtInftyContinuousMap.coe_star,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.star_apply,
        smul_eq_mul, Complex.sub_im, Complex.add_im, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_im, hxf.2 n, hyf.2 n, sub_self, add_zero]

private def stepElem (k : ℕ) : C0 :=
  mkC0 (fun n => if n ≤ k ∧ Even n then (1 : ℂ) else 0) (by
    refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn => ?_
    have hnot : ¬ (n ≤ k ∧ Even n) := fun h => by omega
    simp [hnot])

private def singleElem (n₀ : ℕ) (c : ℝ) : C0 :=
  mkC0 (fun n => if n = n₀ then (c : ℂ) else 0) (by
    refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun n hn => ?_
    have hne : n ≠ n₀ := by omega
    simp [hne])

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458180.main) := by
  intro hmain
  have hmc : MonotoneComplete (Unitization ℂ C0) := hmain C0 propStar_C0
  let f : ℕ → Unitization ℂ C0 := fun k => (stepElem k : Unitization ℂ C0)
  have hf_sa : ∀ k, IsSelfAdjoint (f k) := fun k => by
    rw [unit_selfAdjoint_iff]
    refine ⟨by simp [f], fun n => ?_⟩
    simp only [f, Unitization.snd_inr, stepElem, mkC0, ZeroAtInftyContinuousMap.coe_mk,
      ContinuousMap.coe_mk]
    split_ifs <;> simp
  have hf_mono : ∀ k₁ k₂, k₁ ≤ k₂ → LE' (f k₁) (f k₂) := fun k₁ k₂ hle => by
    refine ⟨f k₂ - f k₁, ?_⟩
    have hsa : IsSelfAdjoint (f k₂ - f k₁) := (hf_sa k₂).sub (hf_sa k₁)
    rw [hsa.star_eq]
    apply Unitization.ext
    · rw [unit_fst_sub, Unitization.fst_mul, unit_fst_sub]
      simp [f]
    · ext n
      rw [unit_snd_sub, Unitization.snd_mul, unit_fst_sub, unit_snd_sub]
      simp only [f, Unitization.fst_inr, sub_self, zero_smul, zero_add, Unitization.snd_inr,
        ZeroAtInftyContinuousMap.coe_sub, ZeroAtInftyContinuousMap.coe_mul,
        Pi.sub_apply, Pi.mul_apply, stepElem, mkC0, ZeroAtInftyContinuousMap.coe_mk]
      change (if n ≤ k₂ ∧ Even n then (1 : ℂ) else 0) - (if n ≤ k₁ ∧ Even n then 1 else 0) =
        ((if n ≤ k₂ ∧ Even n then 1 else 0) - (if n ≤ k₁ ∧ Even n then 1 else 0)) *
        ((if n ≤ k₂ ∧ Even n then 1 else 0) - (if n ≤ k₁ ∧ Even n then 1 else 0))
      by_cases h1 : n ≤ k₁ ∧ Even n
      · have h2 : n ≤ k₂ ∧ Even n := ⟨le_trans h1.1 hle, h1.2⟩
        simp [h1, h2]
      · by_cases h2 : n ≤ k₂ ∧ Even n
        · have hnot : ¬ (n ≤ k₁) := fun h => h1 ⟨h, h2.2⟩
          simp [h1, h2, hnot]
        · simp [h1, h2]
  have hf_bdd : ∃ C : ℝ, ∀ k, ‖f k‖ ≤ C := by
    refine ⟨1, fun k => ?_⟩
    have hidem : star (f k) * f k = f k := by
      rw [(hf_sa k).star_eq]
      apply Unitization.ext
      · simp [f]
      · ext n
        simp only [f, Unitization.snd_mul, Unitization.fst_inr, zero_smul, zero_add,
          Unitization.snd_inr, ZeroAtInftyContinuousMap.coe_mul, Pi.mul_apply,
          stepElem, mkC0, ZeroAtInftyContinuousMap.coe_mk]
        change (if n ≤ k ∧ Even n then (1 : ℂ) else 0) * (if n ≤ k ∧ Even n then 1 else 0) =
          if n ≤ k ∧ Even n then 1 else 0
        split_ifs <;> simp
    have hsq : ‖f k‖ * ‖f k‖ = ‖f k‖ := by
      rw [← CStarRing.norm_star_mul_self, hidem]
    nlinarith [norm_nonneg (f k)]
  obtain ⟨s, hs_sa, hs_ub, hs_lub⟩ := hmc ℕ f hf_sa hf_mono hf_bdd
  have hlim_ev : Tendsto (fun n : ℕ => (evN n s).re) atTop (nhds s.fst.re) := by
    have h0 : Tendsto (fun n : ℕ => (s.snd n).re) atTop (nhds 0) := by
      simpa [Function.comp_def] using
        (Complex.continuous_re.tendsto 0).comp (tendsto_cocompact_iff_atTop.mp s.snd.zero_at_infty')
    have heq : (fun n : ℕ => (evN n s).re) = fun n => s.fst.re + (s.snd n).re := by
      ext n; simp [evN]
    rw [heq]
    simpa using h0.const_add s.fst.re
  have heven_ge : ∀ m : ℕ, 1 ≤ (evN (2 * m) s).re := fun m => by
    have h1 := unit_le_evN (hs_ub (2 * m)) (2 * m)
    have hev_f : (evN (2 * m) (f (2 * m))).re = 1 := by
      simp [evN, f, stepElem, mkC0]
    linarith
  have hsfst_ge : 1 ≤ s.fst.re := by
    have hsub : Tendsto (fun m : ℕ => (evN (2 * m) s).re) atTop (nhds s.fst.re) :=
      hlim_ev.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩)
    exact ge_of_tendsto hsub (Eventually.of_forall heven_ge)
  have htail : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ (evN n s).re := by
    have hmem : Set.Ici (1 / 2 : ℝ) ∈ nhds s.fst.re :=
      Ici_mem_nhds (by linarith)
    exact hlim_ev.eventually hmem
  rw [Filter.eventually_atTop] at htail
  obtain ⟨N, hN⟩ := htail
  set n₀ : ℕ := 2 * N + 1
  have hn₀_ge : (1 / 2 : ℝ) ≤ (evN n₀ s).re := hN n₀ (by omega)
  have hn₀_odd : ¬ Even n₀ := by
    rw [Nat.not_even_iff_odd]
    exact ⟨N, rfl⟩
  let t : Unitization ℂ C0 := s - (singleElem n₀ (1 / 2) : Unitization ℂ C0)
  have ht_sa : IsSelfAdjoint t := by
    refine hs_sa.sub ?_
    rw [unit_selfAdjoint_iff]
    refine ⟨by simp, fun n => ?_⟩
    simp only [Unitization.snd_inr, singleElem, mkC0, ZeroAtInftyContinuousMap.coe_mk,
      ContinuousMap.coe_mk]
    split_ifs <;> simp
  have ht_evN : ∀ n, evN n t = evN n s - (if n = n₀ then ((1 / 2 : ℝ) : ℂ) else 0) := fun n => by
    simp only [t, evN_sub]
    simp [evN, singleElem, mkC0]
  have ht_ub : ∀ k : ℕ, LE' (f k) t := fun k => by
    refine unit_le_of_ev (hf_sa k) ht_sa ?_ ?_
    · rw [unit_fst_sub]
      simp only [f, Unitization.fst_inr, sub_zero, Complex.zero_re]
      linarith
    · intro n
      by_cases hn : n = n₀
      · subst hn
        have hfk0 : (evN n₀ (f k)).re = 0 := by
          simp [evN, f, stepElem, mkC0, hn₀_odd]
        have htn : (evN n₀ t).re = (evN n₀ s).re - 1 / 2 := by
          rw [ht_evN n₀]; simp
        linarith
      · have htn : (evN n t).re = (evN n s).re := by
          rw [ht_evN n]; simp [hn]
        rw [htn]
        exact unit_le_evN (hs_ub k) n
  have hst : LE' s t := hs_lub t ht_sa ht_ub
  have hcontra := unit_le_evN hst n₀
  have htn : (evN n₀ t).re = (evN n₀ s).re - 1 / 2 := by
    rw [ht_evN n₀]; simp
  linarith
