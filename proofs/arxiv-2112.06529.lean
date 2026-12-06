import OMAStatements.S_arxiv_2112_06529
import Mathlib

open Set Filter Topology

noncomputable def OMA.gfun (a u : ℝ) : ℝ := (1 - u ^ a) / (1 - u)

lemma OMA.gfun_eq (a u : ℝ) : OMA.gfun a u = (u ^ a - 1) / (u - 1) := by
  unfold OMA.gfun
  rw [← neg_div_neg_eq]
  ring_nf

lemma OMA.gfun_mono {a : ℝ} (ha : 1 < a) : StrictMonoOn (OMA.gfun a) (Ioo 0 1) := by
  intro x hx y hy hxy
  have hc := strictConvexOn_rpow ha
  have := hc.secant_strict_mono (a := 1) (x := x) (y := y) (by simp)
    (le_of_lt hx.1 : (0:ℝ) ≤ x) (le_of_lt hy.1 : (0:ℝ) ≤ y) (ne_of_lt hx.2) (ne_of_lt hy.2) hxy
  simp only [Real.one_rpow] at this
  rw [OMA.gfun_eq, OMA.gfun_eq]
  exact this

lemma OMA.gfun_gt_one {a u : ℝ} (ha : 1 < a) (hu : u ∈ Ioo (0:ℝ) 1) : 1 < OMA.gfun a u := by
  have h1 : u ^ a < u := Real.rpow_lt_self_of_lt_one hu.1 hu.2 ha
  unfold OMA.gfun
  rw [lt_div_iff₀ (by linarith [hu.2])]
  linarith

lemma OMA.gfun_lt {a u : ℝ} (ha : 1 < a) (hu : u ∈ Ioo (0:ℝ) 1) : OMA.gfun a u < a := by
  have h := one_add_mul_self_lt_rpow_one_add (s := u - 1) (by linarith [hu.1])
    (sub_ne_zero.mpr (ne_of_lt hu.2)) ha
  simp only [add_sub_cancel] at h
  unfold OMA.gfun
  rw [div_lt_iff₀ (by linarith [hu.2])]
  linarith

lemma OMA.gfun_tendsto {a : ℝ} (ha : 1 < a) : Tendsto (OMA.gfun a) (𝓝[<] 1) (𝓝 a) := by
  have hd : HasDerivAt (fun x : ℝ => x ^ a) (a * (1:ℝ) ^ (a - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow, mul_one] at hd
  have := hd.tendsto_slope.mono_left (nhdsWithin_mono _ (fun x (hx : x < 1) => ne_of_lt hx))
  refine this.congr' ?_
  filter_upwards with x
  rw [slope_def_field, OMA.gfun_eq, Real.one_rpow]

lemma OMA.gfun_surj {a : ℝ} (ha : 1 < a) : SurjOn (OMA.gfun a) (Ioo 0 1) (Ioo 1 a) := by
  intro y hy
  obtain ⟨u1, hu1y, hu1⟩ : ∃ u1, y < OMA.gfun a u1 ∧ u1 ∈ Ioo (0:ℝ) 1 := by
    have e1 : ∀ᶠ x in 𝓝[<] (1:ℝ), y < OMA.gfun a x :=
      (OMA.gfun_tendsto ha).eventually (lt_mem_nhds hy.2)
    have e2 : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
    exact (e1.and e2).exists
  have hy0 : 0 < y := by linarith [hy.1]
  set u0 := (y - 1) / (2 * y) with hu0def
  have hu0 : u0 ∈ Ioo (0:ℝ) 1 := by
    constructor
    · apply div_pos <;> linarith [hy.1]
    · rw [div_lt_one (by linarith)]; linarith
  have hu0y : OMA.gfun a u0 < y := by
    have h1 : 0 ≤ u0 ^ a := Real.rpow_nonneg hu0.1.le a
    unfold OMA.gfun
    rw [div_lt_iff₀ (by linarith [hu0.2])]
    have : y * (1 - u0) = (y + 1) / 2 := by rw [hu0def]; field_simp; ring
    linarith [hy.1]
  have hlt : u0 < u1 := by
    by_contra hcon
    push_neg at hcon
    have := (OMA.gfun_mono ha).monotoneOn hu1 hu0 hcon
    linarith
  have hcont : ContinuousOn (OMA.gfun a) (Icc u0 u1) := by
    show ContinuousOn (fun u : ℝ => (1 - u ^ a) / (1 - u)) (Icc u0 u1)
    apply ContinuousOn.div
    · apply ContinuousOn.sub continuousOn_const
      apply ContinuousOn.rpow_const continuousOn_id
      intro x _; right; linarith
    · exact continuousOn_const.sub continuousOn_id
    · intro x hx
      have : x < 1 := lt_of_le_of_lt hx.2 hu1.2
      exact sub_ne_zero.mpr (ne_of_gt this)
  obtain ⟨u, hu, hgu⟩ := intermediate_value_Ioo hlt.le hcont ⟨hu0y, hu1y⟩
  exact ⟨u, ⟨hu0.1.trans hu.1, hu.2.trans hu1.2⟩, hgu⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_06529.main := by
  intro p q hp hpq
  have hp1 : 0 < p - 1 := by linarith
  have ha : 1 < (q - 1) / (p - 1) := by rw [one_lt_div hp1]; linarith
  have hpa : (p - 1) * ((q - 1) / (p - 1)) = q - 1 := by field_simp
  have key : ∀ s ∈ Ioo (0:ℝ) 1,
      OMA.S_arxiv_2112_06529.h p q s = OMA.gfun ((q - 1) / (p - 1)) (s ^ (p - 1)) := by
    intro s hs
    unfold OMA.S_arxiv_2112_06529.h OMA.gfun
    rw [← Real.rpow_mul hs.1.le, hpa]
  have phi_maps : ∀ s ∈ Ioo (0:ℝ) 1, s ^ (p - 1) ∈ Ioo (0:ℝ) 1 := fun s hs =>
    ⟨Real.rpow_pos_of_pos hs.1 _, Real.rpow_lt_one hs.1.le hs.2 hp1⟩
  have hmono : StrictMonoOn (OMA.S_arxiv_2112_06529.h p q) (Ioo 0 1) := by
    intro x hx y hy hxy
    rw [key x hx, key y hy]
    exact OMA.gfun_mono ha (phi_maps x hx) (phi_maps y hy) (Real.rpow_lt_rpow hx.1.le hxy hp1)
  refine ⟨hmono, ?_, hmono.injOn, ?_⟩
  · intro s hs
    rw [key s hs]
    exact ⟨OMA.gfun_gt_one ha (phi_maps s hs), OMA.gfun_lt ha (phi_maps s hs)⟩
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := OMA.gfun_surj ha hy
    have hs : u ^ (1 / (p - 1)) ∈ Ioo (0:ℝ) 1 :=
      ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_lt_one hu.1.le hu.2 (by positivity)⟩
    refine ⟨u ^ (1 / (p - 1)), hs, ?_⟩
    rw [key _ hs, ← Real.rpow_mul hu.1.le, one_div_mul_cancel hp1.ne', Real.rpow_one]
