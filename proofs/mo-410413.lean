import OMAStatements.S_mo_410413

namespace OMA.S_mo_410413

open Set Filter
open scoped Topology

lemma ps_facts {g : ℝ → ℝ} {s : ℝ} (h : positiveSecond g s) :
    HasDerivAt g (deriv g s) s ∧ HasDerivAt (deriv g) (deriv (deriv g) s) s ∧
      0 < deriv (deriv g) s := by
  obtain ⟨a, b, h1, h2, hb⟩ := h
  refine ⟨h1.differentiableAt.hasDerivAt, h2.differentiableAt.hasDerivAt, ?_⟩
  rw [h2.deriv]; exact hb

lemma height_congr {J : Set ℝ} {p q : ℝ → ℝ} (hp : height J p) (hq : ∀ t ∈ J, q t = p t) :
    height J q := by
  rcases hp with h | h | ⟨h0, m, h⟩
  · exact Or.inl fun t ht => (hq t ht).trans (h t ht)
  · exact Or.inr (Or.inl fun t ht => (hq t ht).trans (h t ht))
  · exact Or.inr (Or.inr ⟨h0, m, fun t ht => (hq t ht).trans (h t ht)⟩)

lemma backward (f : ℝ → ℝ) (n : ℕ) (hc : criterion f n) : original f n := by
  obtain ⟨hi, J, σ, w, e, -, hσ, -, ⟨hsrc, htgt, -, hw, -⟩, hk⟩ := hc
  refine ⟨hi, σ ∘ e.symm, ?_, ?_⟩
  · have he : BijOn e.symm ray J := by
      have := e.symm.bijOn
      rw [e.symm_source, e.symm_target, htgt, hsrc] at this
      exact this
    exact hσ.comp he
  · intro k hkn s hs
    obtain ⟨v, hv⟩ := hk k hkn
    have hsym : ∀ s ∈ ray, e.symm s ∈ J ∧ HasDerivAt e.symm (w (e.symm s))⁻¹ s := by
      intro s hs
      have hs' : s ∈ e.target := htgt ▸ hs
      have ht : e.symm s ∈ J := hsrc ▸ e.map_target hs'
      exact ⟨ht, e.hasDerivAt_symm hs' (hw _ ht).1.ne' (hw _ ht).2⟩
    have hG : ∀ s ∈ ray, HasDerivAt (profile f k ∘ (σ ∘ e.symm)) (v (e.symm s)) s := by
      intro s hs
      obtain ⟨ht, hd⟩ := hsym s hs
      have := (hv _ ht).1.comp s hd
      rwa [mul_right_comm, mul_inv_cancel₀ (hw _ ht).1.ne', one_mul] at this
    obtain ⟨ht, hd⟩ := hsym s hs
    obtain ⟨a, ha, hva⟩ := (hv _ ht).2
    refine ⟨_, a * (w (e.symm s))⁻¹, hG s hs, ?_, mul_pos ha (inv_pos.2 (hw _ ht).1)⟩
    have h2 := hva.comp s hd
    apply h2.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (show (0:ℝ) < s from hs)] with y hy
    exact (hG y hy).deriv

lemma build {f : ℝ → ℝ} {n : ℕ} {h : ℝ → ℝ} (hh : BijOn h ray ray)
    (hk : ∀ k ≤ n, ∀ s ∈ ray, positiveSecond (profile f k ∘ h) s)
    (φ φ' : ℝ → ℝ) (hφ : ∀ s ∈ ray, HasDerivAt φ (φ' s) s) (hφc : ContinuousOn φ' ray)
    (hφp : ∀ s ∈ ray, 0 < φ' s) (Q : ℝ → ℝ) (hQ : height (φ '' ray) Q)
    (hQG : ∀ s ∈ ray, profile f 0 (h s) = Q (φ s)) :
    ∃ (J : Set ℝ) (σ w : ℝ → ℝ) (e : OpenPartialHomeomorph ℝ ℝ),
      Convex ℝ J ∧ BijOn σ J ray ∧ height J (profile f 0 ∘ σ) ∧ clock J w e ∧
        ∀ k ≤ n, ∃ v : ℝ → ℝ, ∀ t ∈ J,
          HasDerivAt (profile f k ∘ σ) (w t*v t) t ∧ ∃ a : ℝ, 0 < a ∧ HasDerivAt v a t := by
  have hφcont : ContinuousOn φ ray := fun s hs => (hφ s hs).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn φ ray := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0) hφcont
    intro x hx
    rw [interior_Ioi] at hx
    rw [(hφ x hx).deriv]; exact hφp x hx
  set J := φ '' ray with hJ
  set einv := Function.invFunOn φ ray with heinv
  have hleft : ∀ s ∈ ray, einv (φ s) = s := fun s hs => hmono.injOn.leftInvOn_invFunOn hs
  have hright : ∀ t ∈ J, einv t ∈ ray ∧ φ (einv t) = t := fun t ht =>
    ⟨Function.invFunOn_mem ht, Function.invFunOn_eq ht⟩
  have hnhds : ∀ s ∈ ray, J ∈ 𝓝 (φ s) := by
    intro s hs
    have hs0 : (0:ℝ) < s := hs
    have h1 : s / 2 < s := by linarith
    have h2 : s < 2 * s := by linarith
    have hsub : Icc (s/2) (2*s) ⊆ ray := fun x hx => by
      show (0:ℝ) < x; linarith [hx.1]
    apply mem_of_superset (Ioo_mem_nhds (hmono (show (0:ℝ) < s/2 by positivity) hs h1)
      (hmono hs (show (0:ℝ) < 2*s by positivity) h2))
    refine (intermediate_value_Ioo (by linarith) (hφcont.mono hsub)).trans ?_
    exact image_mono (Ioo_subset_Icc_self.trans hsub)
  have hJopen : IsOpen J := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨s, hs, rfl⟩
    exact hnhds s hs
  have hJnhds : ∀ t ∈ J, J ∈ 𝓝 t := fun t ht => hJopen.mem_nhds ht
  have heinvmono : StrictMonoOn einv J := by
    intro t1 h1 t2 h2 h12
    rw [← hmono.lt_iff_lt (hright t1 h1).1 (hright t2 h2).1, (hright t1 h1).2, (hright t2 h2).2]
    exact h12
  have hcont : ∀ t ∈ J, ContinuousAt einv t := by
    intro t ht
    apply heinvmono.continuousAt_of_image_mem_nhds (hJnhds t ht)
    apply mem_of_superset (Ioi_mem_nhds (show (0:ℝ) < einv t from (hright t ht).1))
    intro s hs
    exact ⟨φ s, ⟨s, hs, rfl⟩, hleft s hs⟩
  let e : OpenPartialHomeomorph ℝ ℝ :=
    { toFun := einv
      invFun := φ
      source := J
      target := ray
      map_source' := fun t ht => (hright t ht).1
      map_target' := fun s hs => ⟨s, hs, rfl⟩
      left_inv' := fun t ht => (hright t ht).2
      right_inv' := fun s hs => hleft s hs
      open_source := hJopen
      open_target := isOpen_Ioi
      continuousOn_toFun := fun t ht => (hcont t ht).continuousWithinAt
      continuousOn_invFun := hφcont }
  have hecoe : (e : ℝ → ℝ) = einv := rfl
  set w : ℝ → ℝ := fun t => (φ' (einv t))⁻¹ with hw
  have hder : ∀ t ∈ J, HasDerivAt einv (w t) t := by
    intro t ht
    apply HasDerivAt.of_local_left_inverse (hcont t ht) (hφ _ (hright t ht).1)
      (hφp _ (hright t ht).1).ne'
    filter_upwards [hJnhds t ht] with y hy
    exact (hright y hy).2
  have hwpos : ∀ t ∈ J, 0 < w t := fun t ht => inv_pos.2 (hφp _ (hright t ht).1)
  have hwc : ContinuousOn w J := by
    apply ContinuousOn.inv₀
    · exact hφc.comp (fun t ht => (hcont t ht).continuousWithinAt) (fun t ht => (hright t ht).1)
    · intro t ht; exact (hφp _ (hright t ht).1).ne'
  have hJconv : Convex ℝ J := by
    rw [Real.convex_iff_isPreconnected]
    exact (isPreconnected_Ioi).image φ hφcont
  have hbij : BijOn einv J ray := by
    refine ⟨fun t ht => (hright t ht).1, heinvmono.injOn, ?_⟩
    intro s hs
    exact ⟨φ s, ⟨s, hs, rfl⟩, hleft s hs⟩
  have h1J : φ 1 ∈ J := ⟨1, by norm_num [ray], rfl⟩
  refine ⟨J, h ∘ einv, w, e, hJconv, hh.comp hbij, ?_, ⟨rfl, rfl, hwc, ?_, φ 1, h1J, ?_⟩, ?_⟩
  · apply height_congr hQ
    intro t ht
    show profile f 0 (h (einv t)) = Q t
    rw [hQG _ (hright t ht).1, (hright t ht).2]
  · intro t ht
    exact ⟨hwpos t ht, hder t ht⟩
  · intro t ht
    rw [hecoe]
    have hsub : uIcc (φ 1) t ⊆ J := hJconv.ordConnected.uIcc_subset h1J ht
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hder x (hsub hx))
      ((hwc.mono hsub).intervalIntegrable)]
    ring
  · intro k hkn
    refine ⟨deriv (profile f k ∘ h) ∘ einv, fun t ht => ?_⟩
    obtain ⟨d1, d2, dpos⟩ := ps_facts (hk k hkn _ (hright t ht).1)
    refine ⟨?_, _, mul_pos dpos (hwpos t ht), d2.comp t (hder t ht)⟩
    have := d1.comp t (hder t ht)
    rw [mul_comm] at this
    exact this

lemma quad (G : ℝ → ℝ)
    (hG : ∀ s ∈ ray, HasDerivAt G (deriv G s) s ∧ HasDerivAt (deriv G) (deriv (deriv G) s) s ∧
      0 < deriv (deriv G) s)
    (s0 : ℝ) (hs0 : s0 ∈ ray) (hz : deriv G s0 = 0) :
    ∃ φ φ' : ℝ → ℝ, (∀ s ∈ ray, HasDerivAt φ (φ' s) s) ∧ ContinuousOn φ' ray ∧
      (∀ s ∈ ray, 0 < φ' s) ∧ φ s0 = 0 ∧ ∀ s ∈ ray, G s = G s0 + (φ s)^2 := by
  have hs0' : (0:ℝ) < s0 := hs0
  set m := G s0 with hm
  set b := deriv (deriv G) s0 with hbdef
  have hb : 0 < b := (hG s0 hs0).2.2
  have hGc : ContinuousOn G ray := fun s hs => (hG s hs).1.continuousAt.continuousWithinAt
  have hG'c : ContinuousOn (deriv G) ray :=
    fun s hs => (hG s hs).2.1.continuousAt.continuousWithinAt
  have hG'mono : StrictMonoOn (deriv G) ray :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hG'c (fun x hx => by
      rw [interior_Ioi] at hx; rw [(hG x hx).2.1.deriv]; exact (hG x hx).2.2)
  have hG'pos : ∀ s ∈ ray, s0 < s → 0 < deriv G s := fun s hs h => hz ▸ hG'mono hs0 hs h
  have hG'neg : ∀ s ∈ ray, s < s0 → deriv G s < 0 := fun s hs h => hz ▸ hG'mono hs hs0 h
  have hGpos : ∀ s ∈ ray, s ≠ s0 → m < G s := by
    intro s hs hne
    have hs' : (0:ℝ) < s := hs
    rcases lt_or_gt_of_ne hne with h | h
    · have hanti : StrictAntiOn G (Ioc 0 s0) := by
        apply strictAntiOn_of_deriv_neg (convex_Ioc 0 s0)
          (hGc.mono (fun x hx => show (0:ℝ) < x from hx.1))
        intro x hx
        rw [interior_Ioc] at hx
        exact hG'neg x hx.1 hx.2
      exact hanti ⟨hs', h.le⟩ ⟨hs0', le_rfl⟩ h
    · have hmono : StrictMonoOn G (Ici s0) := by
        apply strictMonoOn_of_deriv_pos (convex_Ici s0)
          (hGc.mono (fun x hx => show (0:ℝ) < x from lt_of_lt_of_le hs0' hx))
        intro x hx
        rw [interior_Ici] at hx
        exact hG'pos x (lt_trans hs0' hx) hx
      exact hmono (le_refl s0) h.le h
  have hGnn : ∀ s ∈ ray, 0 ≤ G s - m := by
    intro s hs
    by_cases hne : s = s0
    · rw [hne]; simp [hm]
    · linarith [hGpos s hs hne]
  have hslope : Tendsto (fun s => deriv G s / (s - s0)) (𝓝[≠] s0) (𝓝 b) := by
    have := hasDerivAt_iff_tendsto_slope.mp (hG s0 hs0).2.1
    refine this.congr (fun s => ?_)
    rw [slope_def_field, hz, sub_zero]
  have hL : Tendsto (fun s => (G s - m) / (s - s0)^2) (𝓝[≠] s0) (𝓝 (b/2)) := by
    apply HasDerivAt.lhopital_zero_nhdsNE (f' := deriv G) (g' := fun s => 2 * (s - s0))
    · apply eventually_nhdsWithin_of_eventually_nhds
      filter_upwards [Ioi_mem_nhds hs0'] with x hx
      exact (hG x hx).1.sub_const m
    · apply Eventually.of_forall
      intro x
      have h1 : HasDerivAt (fun y : ℝ => (y - s0) * (y - s0)) (1 * (x - s0) + (x - s0) * 1) x :=
        ((hasDerivAt_id' x).sub_const s0).mul ((hasDerivAt_id' x).sub_const s0)
      convert h1 using 1
      · funext y; ring
      · ring
    · exact eventually_nhdsWithin_of_forall fun x hx =>
        mul_ne_zero two_ne_zero (sub_ne_zero.2 hx)
    · have := ((hG s0 hs0).1.continuousAt.tendsto.sub_const m)
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have : Tendsto (fun s : ℝ => (s - s0)^2) (𝓝 s0) (𝓝 ((s0 - s0)^2)) :=
        ((continuous_id.sub continuous_const).pow 2).tendsto s0
      rw [sub_self, zero_pow two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · refine (hslope.div_const 2).congr (fun x => ?_)
      rw [div_div, mul_comm (x - s0) 2]
  classical
  let φ : ℝ → ℝ := fun s => if s0 ≤ s then √(G s - m) else -√(G s - m)
  let φ' : ℝ → ℝ := Function.update (fun s => deriv G s / (2 * φ s)) s0 (√(b/2))
  have hφ0 : φ s0 = 0 := by simp [φ, hm]
  have hφgt : ∀ s ∈ ray, s0 < s → 0 < φ s := by
    intro s hs h
    simp only [φ, if_pos h.le]
    exact Real.sqrt_pos.2 (by linarith [hGpos s hs h.ne'])
  have hφlt : ∀ s ∈ ray, s < s0 → φ s < 0 := by
    intro s hs h
    simp only [φ, if_neg (not_le.2 h)]
    exact neg_neg_of_pos (Real.sqrt_pos.2 (by linarith [hGpos s hs h.ne]))
  have hsq : ∀ s ∈ ray, G s = m + (φ s)^2 := by
    intro s hs
    simp only [φ]
    split_ifs
    · rw [Real.sq_sqrt (hGnn s hs)]; ring
    · rw [neg_sq, Real.sq_sqrt (hGnn s hs)]; ring
  have hslopeφ : Tendsto (fun s => φ s / (s - s0)) (𝓝[≠] s0) (𝓝 (√(b/2))) := by
    have := (Real.continuous_sqrt.tendsto _).comp hL
    refine this.congr (fun x => ?_)
    simp only [Function.comp, φ]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq_eq_abs]
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
    · rw [abs_of_neg (sub_neg.2 (not_le.1 h)), div_neg, neg_div]
  have hd0 : HasDerivAt φ (√(b/2)) s0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine hslopeφ.congr (fun x => ?_)
    rw [slope_def_field, hφ0, sub_zero]
  have hφ : ∀ s ∈ ray, HasDerivAt φ (φ' s) s := by
    intro s hs
    by_cases hne : s = s0
    · subst hne
      simp only [φ', Function.update_self]
      exact hd0
    · have hφ's : φ' s = deriv G s / (2 * φ s) := by
        simp only [φ', Function.update_of_ne hne]
      rw [hφ's]
      have hpos : G s - m ≠ 0 := by linarith [hGpos s hs hne]
      have hd := ((hG s hs).1.sub_const m).sqrt hpos
      rcases lt_or_gt_of_ne hne with h | h
      · have hd' := hd.neg
        have : φ s = -√(G s - m) := by simp only [φ, if_neg (not_le.2 h)]
        rw [this, mul_neg, div_neg]
        apply hd'.congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds h] with y hy
        simp only [φ, if_neg (not_le.2 (show y < s0 from hy)), Pi.neg_apply]
      · have : φ s = √(G s - m) := by simp only [φ, if_pos h.le]
        rw [this]
        apply hd.congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds h] with y hy
        simp only [φ, if_pos (show s0 < y from hy).le]
  have hpos' : ∀ s ∈ ray, 0 < φ' s := by
    intro s hs
    by_cases hne : s = s0
    · subst hne
      simp only [φ', Function.update_self]
      exact Real.sqrt_pos.2 (half_pos hb)
    · simp only [φ', Function.update_of_ne hne]
      rcases lt_or_gt_of_ne hne with h | h
      · exact div_pos_of_neg_of_neg (hG'neg s hs h)
          (mul_neg_of_pos_of_neg two_pos (hφlt s hs h))
      · exact div_pos (hG'pos s hs h) (mul_pos two_pos (hφgt s hs h))
  have hcont : ContinuousOn φ' ray := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    by_cases hne : s = s0
    · subst hne
      simp only [φ']
      rw [continuousAt_update_same]
      have hsb : √(b/2) ≠ 0 := (Real.sqrt_pos.2 (half_pos hb)).ne'
      have hlim := hslope.div (hslopeφ.const_mul 2) (mul_ne_zero two_ne_zero hsb)
      have heq : b / (2 * √(b/2)) = √(b/2) := by
        have hss := Real.mul_self_sqrt (show (0:ℝ) ≤ b/2 by linarith)
        rw [div_eq_iff (mul_ne_zero two_ne_zero hsb)]
        linear_combination (-2) * hss
      rw [heq] at hlim
      apply hlim.congr'
      have hev : ∀ᶠ x in 𝓝[≠] s, x ∈ ray ∧ x ≠ s :=
        (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hs)).and self_mem_nhdsWithin
      filter_upwards [hev] with x ⟨hx, hxne⟩
      have hφx : φ x ≠ 0 := by
        rcases lt_or_gt_of_ne hxne with h | h
        · exact (hφlt x hx h).ne
        · exact (hφgt x hx h).ne'
      have hsub : x - s ≠ 0 := sub_ne_zero.2 hxne
      simp only [Pi.div_apply]
      field_simp
    · rw [continuousAt_update_of_ne hne]
      have hφx : φ s ≠ 0 := by
        rcases lt_or_gt_of_ne hne with h | h
        · exact (hφlt s hs h).ne
        · exact (hφgt s hs h).ne'
      exact (hG s hs).2.1.continuousAt.div (continuousAt_const.mul (hφ s hs).continuousAt)
        (mul_ne_zero two_ne_zero hφx)
  exact ⟨φ, φ', hφ, hcont, hpos', hφ0, hsq⟩

lemma forward (f : ℝ → ℝ) (n : ℕ) (ho : original f n) : criterion f n := by
  obtain ⟨hi, h, hh, hk⟩ := ho
  refine ⟨hi, ?_⟩
  have hG : ∀ s ∈ ray, HasDerivAt (profile f 0 ∘ h) (deriv (profile f 0 ∘ h) s) s ∧
      HasDerivAt (deriv (profile f 0 ∘ h)) (deriv (deriv (profile f 0 ∘ h)) s) s ∧
      0 < deriv (deriv (profile f 0 ∘ h)) s :=
    fun s hs => ps_facts (hk 0 (Nat.zero_le _) s hs)
  set G := profile f 0 ∘ h with hGdef
  have hG'c : ContinuousOn (deriv G) ray :=
    fun s hs => (hG s hs).2.1.continuousAt.continuousWithinAt
  by_cases hA : ∃ s0 ∈ ray, deriv G s0 = 0
  · obtain ⟨s0, hs0, hz⟩ := hA
    obtain ⟨φ, φ', hφ, hφc, hφp, hφ0, hsq⟩ := quad G hG s0 hs0 hz
    exact build hh hk φ φ' hφ hφc hφp (fun t => G s0 + t^2)
      (Or.inr (Or.inr ⟨⟨s0, hs0, hφ0⟩, G s0, fun t _ => rfl⟩)) (fun s hs => hsq s hs)
  by_cases hB : ∀ s ∈ ray, 0 < deriv G s
  · exact build hh hk G (deriv G) (fun s hs => (hG s hs).1) hG'c hB id
      (Or.inl fun t _ => rfl) (fun s hs => rfl)
  by_cases hC : ∀ s ∈ ray, deriv G s < 0
  · exact build hh hk (fun s => -G s) (fun s => -deriv G s) (fun s hs => (hG s hs).1.neg)
      hG'c.neg (fun s hs => neg_pos.2 (hC s hs)) (fun t => -t)
      (Or.inr (Or.inl fun t _ => rfl)) (fun s hs => by simp [G])
  exfalso
  push_neg at hB hC
  obtain ⟨s1, hs1, h1⟩ := hB
  obtain ⟨s2, hs2, h2⟩ := hC
  have hsub : uIcc s1 s2 ⊆ ray := (convex_Ioi (0:ℝ)).ordConnected.uIcc_subset hs1 hs2
  obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc (hG'c.mono hsub)
    (show (0:ℝ) ∈ uIcc (deriv G s1) (deriv G s2) from ⟨by simp [h1], by simp [h2]⟩)
  exact hA ⟨s, hsub hs, hs0⟩

end OMA.S_mo_410413

theorem OMA.solution : type_of% @OMA.S_mo_410413.main := by
  intro f n
  exact ⟨OMA.S_mo_410413.forward f n, OMA.S_mo_410413.backward f n⟩
