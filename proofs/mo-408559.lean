import OMAStatements.S_mo_408559

namespace OMA.X_mo_408559
open scoped ContDiff Manifold
open Real Set Filter Topology

noncomputable def F (p : ℝ × ℝ) : ℝ := Real.exp p.2 * Real.cos p.1

theorem F_zero_iff (p : ℝ × ℝ) : F p = 0 ↔ Real.cos p.1 = 0 := by
  simp [F, (Real.exp_pos _).ne']

theorem contDiff_F : ContDiff ℝ ∞ F :=
  (Real.contDiff_exp.comp contDiff_snd).mul (Real.contDiff_cos.comp contDiff_fst)

theorem hasFDerivAt_F (p : ℝ × ℝ) :
    HasFDerivAt F (Real.exp p.2 • ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      Real.cos p.1 • (Real.exp p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => Real.exp q.2)
      (Real.exp p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_exp p.2).comp_hasFDerivAt p (hasFDerivAt_snd)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => Real.cos q.1)
      ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p (hasFDerivAt_fst)
  exact h1.mul h2

theorem surj_F (p : ℝ × ℝ) : Function.Surjective (fderiv ℝ F p) := by
  rw [(hasFDerivAt_F p).fderiv]
  intro t
  have he := (Real.exp_pos p.2).ne'
  by_cases hc : Real.cos p.1 = 0
  · have hs : Real.sin p.1 ≠ 0 := by
      intro hs
      have := Real.sin_sq_add_cos_sq p.1
      rw [hs, hc] at this
      norm_num at this
    refine ⟨(-t / (Real.exp p.2 * Real.sin p.1), 0), ?_⟩
    simp
    field_simp
  · refine ⟨(0, t / (Real.exp p.2 * Real.cos p.1)), ?_⟩
    simp
    field_simp

end OMA.X_mo_408559

namespace OMA.X_mo_408559
open scoped ContDiff Manifold
open Real Set Filter Topology

theorem cos_pos_near_right {x : ℝ} (h1 : |x - π / 2| < 1) (h2 : 0 < Real.cos x) :
    x ∈ Ioo (-(π / 2)) (π / 2) := by
  rw [abs_lt] at h1
  have hpi := Real.pi_gt_three
  constructor
  · linarith
  · by_contra h
    push Not at h
    have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    linarith

theorem cos_pos_near_left {x : ℝ} (h1 : |x - -(π / 2)| < 1) (h2 : 0 < Real.cos x) :
    x ∈ Ioo (-(π / 2)) (π / 2) := by
  have h1' : |(-x) - π / 2| < 1 := by
    rw [show (-x) - π / 2 = -(x - -(π / 2)) by ring, abs_neg]; exact h1
  have h2' : 0 < Real.cos (-x) := by rw [Real.cos_neg]; exact h2
  have := cos_pos_near_right h1' h2'
  constructor <;> linarith [this.1, this.2]

theorem not_triv (Fib : Type) [TopologicalSpace Fib] (e : Bundle.Trivialization Fib F)
    (h0 : (0 : ℝ) ∈ e.baseSet) : False := by
  set p : ℝ × ℝ := (π / 2, 0) with hpdef
  set q : ℝ × ℝ := (-(π / 2), 0) with hqdef
  have hFp : F p = 0 := by simp [F, p]
  have hFq : F q = 0 := by simp [F, q]
  have hp : p ∈ e.source := by rw [e.mem_source, hFp]; exact h0
  have hq : q ∈ e.source := by rw [e.mem_source, hFq]; exact h0
  set u := (e p).2
  set v := (e q).2
  have hep : e p = (0, u) := by rw [← e.mk_proj_snd hp, hFp]
  have heq : e q = (0, v) := by rw [← e.mk_proj_snd hq, hFq]
  have htu : ∀ c ∈ e.baseSet, ((c, u) : ℝ × Fib) ∈ e.target := fun c hc => e.mem_target.2 hc
  have htv : ∀ c ∈ e.baseSet, ((c, v) : ℝ × Fib) ∈ e.target := fun c hc => e.mem_target.2 hc
  have hsp : e.toOpenPartialHomeomorph.symm (0, u) = p := by
    rw [← hep]; exact e.toOpenPartialHomeomorph.left_inv hp
  have hsq : e.toOpenPartialHomeomorph.symm (0, v) = q := by
    rw [← heq]; exact e.toOpenPartialHomeomorph.left_inv hq
  have cu : ContinuousAt (fun c : ℝ => e.toOpenPartialHomeomorph.symm (c, u)) 0 :=
    (e.toOpenPartialHomeomorph.continuousOn_symm.continuousAt
      (e.toOpenPartialHomeomorph.open_target.mem_nhds (htu 0 h0))).comp
      (f := fun c : ℝ => ((c, u) : ℝ × Fib)) (continuous_id.prodMk continuous_const).continuousAt
  have cv : ContinuousAt (fun c : ℝ => e.toOpenPartialHomeomorph.symm (c, v)) 0 :=
    (e.toOpenPartialHomeomorph.continuousOn_symm.continuousAt
      (e.toOpenPartialHomeomorph.open_target.mem_nhds (htv 0 h0))).comp
      (f := fun c : ℝ => ((c, v) : ℝ × Fib)) (continuous_id.prodMk continuous_const).continuousAt
  have ev1 : ∀ᶠ c in 𝓝 (0 : ℝ), dist (e.toOpenPartialHomeomorph.symm (c, u)) p < 1 := by
    have := cu.tendsto
    rw [hsp] at this
    exact this.eventually (Metric.ball_mem_nhds p one_pos)
  have ev2 : ∀ᶠ c in 𝓝 (0 : ℝ), dist (e.toOpenPartialHomeomorph.symm (c, v)) q < 1 := by
    have := cv.tendsto
    rw [hsq] at this
    exact this.eventually (Metric.ball_mem_nhds q one_pos)
  have ev3 : ∀ᶠ c in 𝓝 (0 : ℝ), c ∈ e.baseSet := e.open_baseSet.mem_nhds h0
  obtain ⟨c, ⟨⟨hc1, hc2⟩, hc3⟩, hcpos⟩ :=
    (((ev1.and ev2).and ev3).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0) |>.exists
  set P := e.toOpenPartialHomeomorph.symm (c, u) with hPdef
  set Q := e.toOpenPartialHomeomorph.symm (c, v) with hQdef
  have hcpos' : (0 : ℝ) < c := hcpos
  have hFP : F P = c := e.proj_symm_apply (htu c hc3)
  have hFQ : F Q = c := e.proj_symm_apply (htv c hc3)
  have hePu : e P = (c, u) := e.apply_symm_apply (htu c hc3)
  have heQv : e Q = (c, v) := e.apply_symm_apply (htv c hc3)
  have cospos : ∀ z : ℝ × ℝ, F z = c → 0 < Real.cos z.1 := by
    intro z hz
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos z.2).le h
    unfold F at hz
    linarith
  have hP1 : |P.1 - π / 2| < 1 := by
    have h := hc1
    rw [Prod.dist_eq] at h
    have h' := lt_of_le_of_lt (le_max_left _ _) h
    rw [Real.dist_eq] at h'
    simpa [p] using h'
  have hQ1 : |Q.1 - -(π / 2)| < 1 := by
    have h := hc2
    rw [Prod.dist_eq] at h
    have h' := lt_of_le_of_lt (le_max_left _ _) h
    rw [Real.dist_eq] at h'
    simpa [q] using h'
  have hPI := cos_pos_near_right hP1 (cospos P hFP)
  have hQI := cos_pos_near_left hQ1 (cospos Q hFQ)
  set x : ℝ → ℝ := fun t => P.1 + t * (Q.1 - P.1) with hxdef
  have hxI : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ Ioo (-(π / 2)) (π / 2) := by
    intro t ht
    obtain ⟨h0t, h1t⟩ := ht
    obtain ⟨a1, a2⟩ := hPI
    obtain ⟨b1, b2⟩ := hQI
    simp only [hxdef]
    constructor
    · rcases le_total P.1 Q.1 with h | h
      · nlinarith
      · nlinarith
    · rcases le_total P.1 Q.1 with h | h
      · nlinarith
      · nlinarith
  have hcosx : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Real.cos (x t) := fun t ht =>
    Real.cos_pos_of_mem_Ioo (hxI t ht)
  set γ : ℝ → ℝ × ℝ := fun t => (x t, Real.log c - Real.log (Real.cos (x t))) with hγdef
  have hγF : ∀ t ∈ Icc (0 : ℝ) 1, F (γ t) = c := by
    intro t ht
    have h := hcosx t ht
    simp only [F, hγdef]
    rw [Real.exp_sub, Real.exp_log hcpos', Real.exp_log h]
    field_simp
  have hγsrc : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ e.source := fun t ht => by
    rw [e.mem_source, hγF t ht]; exact hc3
  have snd_eq : ∀ z : ℝ × ℝ, F z = c → z.2 = Real.log c - Real.log (Real.cos z.1) := by
    intro z hz
    have h := cospos z hz
    have h2 : Real.exp z.2 = c / Real.cos z.1 := by
      unfold F at hz
      field_simp
      linarith
    rw [← Real.log_exp z.2, h2, Real.log_div hcpos'.ne' h.ne']
  have hγ0 : γ 0 = P := by
    refine Prod.ext (by simp [hγdef, hxdef]) ?_
    simp only [hγdef, hxdef, zero_mul, add_zero]
    exact (snd_eq P hFP).symm
  have hγ1 : γ 1 = Q := by
    have hx1 : x 1 = Q.1 := by simp [hxdef]
    refine Prod.ext (by simp only [hγdef]; exact hx1) ?_
    simp only [hγdef]
    rw [hx1]
    exact (snd_eq Q hFQ).symm
  have hxc : Continuous x := by simp only [hxdef]; fun_prop
  have hγc : ContinuousOn γ (Icc 0 1) := by
    refine hxc.continuousOn.prodMk (continuousOn_const.sub ?_)
    exact ContinuousOn.log (Real.continuous_cos.comp hxc).continuousOn
      (fun t ht => (hcosx t ht).ne')
  have heγ : ContinuousOn (fun t => e (γ t)) (Icc 0 1) :=
    e.toOpenPartialHomeomorph.continuousOn.comp hγc (fun t ht => hγsrc t ht)
  set Φ : ℝ → ℝ × ℝ := fun t => e.toOpenPartialHomeomorph.symm (0, (e (γ t)).2) with hΦdef
  have hΦc : ContinuousOn Φ (Icc 0 1) := by
    refine e.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuousOn_const.prodMk (continuous_snd.comp_continuousOn heγ)) ?_
    intro t _
    exact e.mem_target.2 h0
  have hΦF : ∀ t, F (Φ t) = 0 := fun t => e.proj_symm_apply (e.mem_target.2 h0)
  have hΦ0 : Φ 0 = p := by
    simp only [hΦdef]; rw [hγ0, hePu]; exact hsp
  have hΦ1 : Φ 1 = q := by
    simp only [hΦdef]; rw [hγ1, heQv]; exact hsq
  have ivt := intermediate_value_Icc' (zero_le_one' ℝ) (continuous_fst.comp_continuousOn hΦc)
  have hmem : (0 : ℝ) ∈ Icc ((fun t => (Φ t).1) 1) ((fun t => (Φ t).1) 0) := by
    simp only [hΦ0, hΦ1, p, q]
    constructor <;> linarith [Real.pi_pos]
  obtain ⟨t, _, ht⟩ := ivt hmem
  have h := (F_zero_iff _).1 (hΦF t)
  have ht' : (Φ t).1 = 0 := ht
  rw [ht', Real.cos_zero] at h
  exact one_ne_zero h

end OMA.X_mo_408559

namespace OMA.X_mo_408559
open scoped ContDiff Manifold
open Real Set Filter Topology

abbrev AD (A B : Set (ℝ × ℝ)) : Prop := OMA.S_mo_408559.AreDiffeomorphic (E := ℝ × ℝ) A B

theorem ad_of (A B : Set (ℝ × ℝ)) (φ ψ : ℝ × ℝ → ℝ × ℝ) (h1 : MapsTo φ A B) (h2 : MapsTo ψ B A)
    (h3 : LeftInvOn ψ φ A) (h4 : LeftInvOn φ ψ B) (h5 : ContDiffOn ℝ ∞ φ A)
    (h6 : ContDiffOn ℝ ∞ ψ B) : AD A B :=
  ⟨φ, ψ, h1, h2, h3, h4, contMDiffOn_iff_contDiffOn.2 h5, contMDiffOn_iff_contDiffOn.2 h6⟩

theorem ad_symm {A B : Set (ℝ × ℝ)} (h : AD A B) : AD B A := by
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨ψ, φ, h2, h1, h4, h3, h6, h5⟩

theorem ad_trans {A B C : Set (ℝ × ℝ)} (h : AD A B) (h' : AD B C) : AD A C := by
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨φ', ψ', h1', h2', h3', h4', h5', h6'⟩ := h'
  refine ⟨φ' ∘ φ, ψ ∘ ψ', h1'.comp h1, h2.comp h2', ?_, ?_, h5'.comp h5 h1, h6.comp h6' h2'⟩
  · intro x hx
    simp only [Function.comp]
    rw [h3' (h1 hx), h3 hx]
  · intro x hx
    simp only [Function.comp]
    rw [h4 (h2' hx), h4' hx]

theorem ad_shift (a s k c d : ℝ) (hk : ∀ x, Real.cos (x + a) = k * Real.cos x) (hk0 : k ≠ 0)
    (hd : d = Real.exp s * k * c) : AD (F ⁻¹' {c}) (F ⁻¹' {d}) := by
  refine ad_of _ _ (fun p => (p.1 + a, p.2 + s)) (fun p => (p.1 - a, p.2 - s)) ?_ ?_ ?_ ?_
    (by fun_prop) (by fun_prop)
  · intro p hp
    simp only [mem_preimage, mem_singleton_iff, F] at hp ⊢
    rw [hk, Real.exp_add, hd, ← hp]
    ring
  · intro p hp
    simp only [mem_preimage, mem_singleton_iff, F] at hp ⊢
    have h := hk (p.1 - a)
    rw [sub_add_cancel] at h
    have hc : Real.cos (p.1 - a) = Real.cos p.1 / k := by
      field_simp; linarith
    rw [hc, Real.exp_sub, hd] at *
    have he := (Real.exp_pos s).ne'
    field_simp
    rw [← hp]
  · intro p _
    simp
  · intro p _
    simp

end OMA.X_mo_408559

namespace OMA.X_mo_408559
open scoped ContDiff Manifold
open Real Set Filter Topology

theorem cos_zero_form {x : ℝ} (h : Real.cos x = 0) : x = π / 2 + (⌊x / π⌋ : ℝ) * π := by
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h
  have hpi := Real.pi_pos
  have hx : x / π = k + 1 / 2 := by rw [hk]; field_simp
  have hfl : ⌊x / π⌋ = k := by
    rw [Int.floor_eq_iff, hx]; constructor <;> linarith
  rw [hfl, hk]; ring

theorem floor_mid (t : ℝ) (m : ℤ) (ht : t ∈ Ioo (-(π / 2)) (π / 2)) :
    ⌊(t + (m : ℝ) * (2 * π) + π) / (2 * π)⌋ = m := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := ht
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem floor_half (m : ℤ) : ⌊(π / 2 + (m : ℝ) * π) / π⌋ = m := by
  have hpi := Real.pi_pos
  have hx : (π / 2 + (m : ℝ) * π) / π = m + 1 / 2 := by field_simp; ring
  rw [Int.floor_eq_iff, hx]; constructor <;> linarith

theorem one_form {q : ℝ × ℝ} (hq : F q = 1) :
    q.1 - (⌊(q.1 + π) / (2 * π)⌋ : ℝ) * (2 * π) ∈ Ioo (-(π / 2)) (π / 2) := by
  have hpi := Real.pi_pos
  set m := ⌊(q.1 + π) / (2 * π)⌋
  have hm1 : (m : ℝ) ≤ (q.1 + π) / (2 * π) := Int.floor_le _
  have hm2 : (q.1 + π) / (2 * π) < m + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at hm1
  rw [div_lt_iff₀ (by positivity)] at hm2
  set t := q.1 - (m : ℝ) * (2 * π)
  have hct : Real.cos t = Real.cos q.1 := Real.cos_sub_int_mul_two_pi _ _
  have hcpos : 0 < Real.cos q.1 := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos q.2).le h
    unfold F at hq
    linarith
  constructor
  · by_contra h
    push Not at h
    have h' : Real.cos (-t) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith)
      (by nlinarith)
    rw [Real.cos_neg, hct] at h'
    linarith
  · by_contra h
    push Not at h
    have h' : Real.cos t ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h (by nlinarith)
    rw [hct] at h'
    linarith

noncomputable def phi0 (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.arctan p.2 + (⌊p.1 / π⌋ : ℝ) * (2 * π), Real.log (1 + p.2 ^ 2) / 2)

noncomputable def psi0 (q : ℝ × ℝ) : ℝ × ℝ :=
  (π / 2 + (⌊(q.1 + π) / (2 * π)⌋ : ℝ) * π,
    Real.tan (q.1 - (⌊(q.1 + π) / (2 * π)⌋ : ℝ) * (2 * π)))

theorem F_phi0 (p : ℝ × ℝ) : F (phi0 p) = 1 := by
  simp only [F, phi0]
  have h1 : (0 : ℝ) < 1 + p.2 ^ 2 := by positivity
  rw [← Real.log_sqrt h1.le, Real.exp_log (Real.sqrt_pos.2 h1), Real.cos_add_int_mul_two_pi,
    Real.cos_arctan]
  have : Real.sqrt (1 + p.2 ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  field_simp

theorem F_psi0 (q : ℝ × ℝ) : F (psi0 q) = 0 := by
  rw [F_zero_iff]
  simp only [psi0]
  exact Real.cos_eq_zero_iff.2 ⟨⌊(q.1 + π) / (2 * π)⌋, by ring⟩

theorem ad_zero_one : AD (F ⁻¹' {0}) (F ⁻¹' {1}) := by
  have hpi := Real.pi_pos
  refine ad_of _ _ phi0 psi0 (fun p _ => F_phi0 p) (fun q _ => F_psi0 q) ?_ ?_ ?_ ?_
  · intro p hp
    have hc : Real.cos p.1 = 0 := (F_zero_iff p).1 hp
    have hp1 := cos_zero_form hc
    set k := ⌊p.1 / π⌋
    have hfl : ⌊(Real.arctan p.2 + (k : ℝ) * (2 * π) + π) / (2 * π)⌋ = k :=
      floor_mid _ k ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    simp only [psi0, phi0]
    rw [hfl]
    refine Prod.ext ?_ ?_
    · simp only; rw [hp1]
    · simp only
      rw [add_sub_cancel_right, Real.tan_arctan]
  · intro q hq
    have hq' : F q = 1 := hq
    have ht := one_form hq'
    set m := ⌊(q.1 + π) / (2 * π)⌋ with hm
    set t := q.1 - (m : ℝ) * (2 * π) with htdef
    have hfl : ⌊(π / 2 + (m : ℝ) * π) / π⌋ = m := floor_half m
    simp only [phi0, psi0]
    rw [← hm, hfl]
    have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ht
    refine Prod.ext ?_ ?_
    · simp only
      rw [Real.arctan_tan ht.1 ht.2, htdef]; ring
    · simp only
      have h1 : 1 + Real.tan t ^ 2 = (Real.cos t ^ 2)⁻¹ := by
        rw [← Real.inv_one_add_tan_sq hcos.ne', inv_inv]
      rw [h1, Real.log_inv, Real.log_pow]
      have hct : Real.cos t = Real.cos q.1 := Real.cos_sub_int_mul_two_pi _ _
      have h2 : Real.exp q.2 = (Real.cos q.1)⁻¹ := by
        unfold F at hq'
        rw [← hct] at hq' ⊢
        field_simp
        linarith
      have h3 : q.2 = -Real.log (Real.cos t) := by
        rw [← Real.log_exp q.2, h2, Real.log_inv, hct]
      rw [h3]; push_cast; ring
  · intro p hp
    have hc : Real.cos p.1 = 0 := (F_zero_iff p).1 hp
    have hp1 := cos_zero_form hc
    set k := ⌊p.1 / π⌋ with hk
    let g : ℝ × ℝ → ℝ × ℝ := fun p' =>
      (Real.arctan p'.2 + (k : ℝ) * (2 * π), Real.log (1 + p'.2 ^ 2) / 2)
    have hg : ContDiff ℝ ∞ g := by
      refine ((Real.contDiff_arctan.comp contDiff_snd).add contDiff_const).prodMk ?_
      exact (ContDiff.log (contDiff_const.add (contDiff_snd.pow 2))
        (fun p' => by positivity)).div_const 2
    have hI : p.1 ∈ Ioo ((k : ℝ) * π) (((k : ℝ) + 1) * π) := by
      rw [hp1]; constructor <;> nlinarith
    have hev : ∀ᶠ p' in 𝓝 p, phi0 p' = g p' := by
      filter_upwards [(continuous_fst.tendsto p).eventually (Ioo_mem_nhds hI.1 hI.2)] with p' hp'
      have hfl : ⌊p'.1 / π⌋ = k := by
        rw [Int.floor_eq_iff]
        obtain ⟨a1, a2⟩ := hp'
        constructor
        · rw [le_div_iff₀ hpi]; linarith
        · rw [div_lt_iff₀ hpi]; linarith
      simp only [phi0, g, hfl]
    exact (hg.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq
      (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds
  · intro q hq
    have hq' : F q = 1 := hq
    have ht := one_form hq'
    set m := ⌊(q.1 + π) / (2 * π)⌋ with hm
    let g : ℝ × ℝ → ℝ × ℝ := fun q' =>
      (π / 2 + (m : ℝ) * π, Real.tan (q'.1 - (m : ℝ) * (2 * π)))
    have hcos : Real.cos (q.1 - (m : ℝ) * (2 * π)) ≠ 0 := (Real.cos_pos_of_mem_Ioo ht).ne'
    have hg : ContDiffAt ℝ ∞ g q := by
      refine contDiffAt_const.prodMk ?_
      exact ContDiffAt.comp (g := Real.tan) (f := fun q' : ℝ × ℝ => q'.1 - (m : ℝ) * (2 * π)) q
        (Real.contDiffAt_tan.2 hcos) (contDiffAt_fst.sub contDiffAt_const)
    have hI : q.1 ∈ Ioo ((m : ℝ) * (2 * π) - π / 2) ((m : ℝ) * (2 * π) + π / 2) := by
      obtain ⟨a1, a2⟩ := ht; constructor <;> linarith
    have hev : ∀ᶠ q' in 𝓝 q, psi0 q' = g q' := by
      filter_upwards [(continuous_fst.tendsto q).eventually (Ioo_mem_nhds hI.1 hI.2)] with q' hq''
      have hfl : ⌊(q'.1 + π) / (2 * π)⌋ = m := by
        have := floor_mid (q'.1 - (m : ℝ) * (2 * π)) m
          ⟨by linarith [hq''.1], by linarith [hq''.2]⟩
        rwa [sub_add_cancel] at this
      simp only [psi0, g, hfl]
    exact (hg.contDiffWithinAt).congr_of_eventuallyEq
      (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds

end OMA.X_mo_408559

namespace OMA.X_mo_408559
open scoped ContDiff Manifold
open Real Set Filter Topology OMA.S_mo_408559

theorem ad_to_one (a : ℝ) : AD (F ⁻¹' {a}) (F ⁻¹' {1}) := by
  rcases lt_trichotomy a 0 with h | h | h
  · refine ad_shift π (-Real.log (-a)) (-1) a 1 (fun x => by rw [Real.cos_add_pi]; ring)
      (by norm_num) ?_
    rw [Real.exp_neg, Real.exp_log (by linarith)]
    have : a ≠ 0 := h.ne
    field_simp
  · subst h; exact ad_zero_one
  · refine ad_shift 0 (-Real.log a) 1 a 1 (fun x => by simp) one_ne_zero ?_
    rw [Real.exp_neg, Real.exp_log h]
    field_simp

theorem main' : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E M)
    (_ : IsManifold 𝓘(ℝ, E) ∞ M) (_ : T2Space M) (_ : SecondCountableTopology M)
    (E' : Type) (_ : NormedAddCommGroup E') (_ : NormedSpace ℝ E')
    (_ : FiniteDimensional ℝ E') (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace E' N)
    (_ : IsManifold 𝓘(ℝ, E') ∞ N) (_ : T2Space N) (_ : SecondCountableTopology N)
    (f : M → N),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f ∧
    (∀ x : M, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x)) ∧
    (∀ a b : N, AreDiffeomorphic (E := E) (f ⁻¹' {a}) (f ⁻¹' {b})) ∧
    ¬ IsSmoothFiberBundle (E := E) (E' := E') f := by
  refine ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, ℝ × ℝ, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ℝ, inferInstance, inferInstance, inferInstance, ℝ,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, F, ?_, ?_, ?_, ?_⟩
  · exact contMDiff_iff_contDiff.2 contDiff_F
  · intro x
    rw [mfderiv_eq_fderiv]
    exact surj_F x
  · intro a b
    exact ad_trans (ad_to_one a) (ad_symm (ad_to_one b))
  · intro h
    obtain ⟨EF, _, _, _, Fib, _, _, _, e, hb, -⟩ := h 0
    exact not_triv Fib e hb

end OMA.X_mo_408559

theorem OMA.solution : type_of% @OMA.S_mo_408559.main := by
  exact OMA.X_mo_408559.main'
