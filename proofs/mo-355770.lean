import OMAStatements.S_mo_355770
import Mathlib

open Set MeasureTheory OMA.S_mo_355770

open scoped Pointwise

namespace M4_355770

open Complex

noncomputable def φ (z : ℂ) : ℂ := (z + 1 / 2) / (1 + z / 2)
noncomputable def ψ (z : ℂ) : ℂ := (z - 1 / 2) / (1 - z / 2)

lemma memD {z : ℂ} : z ∈ D ↔ ‖z‖ ≤ 1 := by
  simp [D, Metric.mem_closedBall, dist_zero_right]

lemma den1_ne {z : ℂ} (hz : z ∈ D) : 1 + z / 2 ≠ 0 := by
  intro h
  have h1 : z = -2 := by linear_combination 2 * h
  rw [memD, h1] at hz
  norm_num at hz

lemma den2_ne {z : ℂ} (hz : z ∈ D) : 1 - z / 2 ≠ 0 := by
  intro h
  have h1 : z = 2 := by linear_combination -2 * h
  rw [memD, h1] at hz
  norm_num at hz

lemma nsq_le {z : ℂ} : ‖z‖ ≤ 1 ↔ normSq z ≤ 1 := by
  rw [Complex.normSq_eq_norm_sq]
  constructor
  · intro h; nlinarith [norm_nonneg z]
  · intro h; nlinarith [norm_nonneg z]

lemma φ_maps : MapsTo φ D D := by
  intro z hz
  have hd := den1_ne hz
  have hz' : normSq z ≤ 1 := nsq_le.mp (memD.mp hz)
  rw [memD, nsq_le, φ, Complex.normSq_div, div_le_one (Complex.normSq_pos.mpr hd)]
  simp only [Complex.normSq_apply, add_re, add_im, div_re, div_im, one_re, one_im] at hz' ⊢
  norm_num
  nlinarith

lemma ψ_maps : MapsTo ψ D D := by
  intro z hz
  have hd := den2_ne hz
  have hz' : normSq z ≤ 1 := nsq_le.mp (memD.mp hz)
  rw [memD, nsq_le, ψ, Complex.normSq_div, div_le_one (Complex.normSq_pos.mpr hd)]
  simp only [Complex.normSq_apply, sub_re, sub_im, div_re, div_im, one_re, one_im] at hz' ⊢
  norm_num
  nlinarith

lemma ψφ {z : ℂ} (hz : z ∈ D) : ψ (φ z) = z := by
  have hd := den1_ne hz
  have hd2 : (2 : ℂ) + z ≠ 0 := by intro h; apply hd; linear_combination h / 2
  have e1 : φ z - 1 / 2 = (3 / 4 * z) / (1 + z / 2) := by
    unfold φ; field_simp; ring
  have e2 : 1 - φ z / 2 = (3 / 4) / (1 + z / 2) := by
    unfold φ; field_simp; ring
  rw [ψ, e1, e2, div_div_div_cancel_right₀ hd]
  field_simp

lemma φψ {z : ℂ} (hz : z ∈ D) : φ (ψ z) = z := by
  have hd := den2_ne hz
  have hd2 : (2 : ℂ) - z ≠ 0 := by intro h; apply hd; linear_combination h / 2
  have e1 : ψ z + 1 / 2 = (3 / 4 * z) / (1 - z / 2) := by
    unfold ψ; field_simp; ring
  have e2 : 1 + ψ z / 2 = (3 / 4) / (1 - z / 2) := by
    unfold ψ; field_simp; ring
  rw [φ, e1, e2, div_div_div_cancel_right₀ hd]
  field_simp

lemma φ_smooth : ContDiffOn ℝ ⊤ φ D := by
  have : ContDiffOn ℂ ⊤ φ D := by
    unfold φ
    exact (contDiffOn_id.add contDiffOn_const).div
      (contDiffOn_const.add (contDiffOn_id.div_const _)) (fun z hz => den1_ne hz)
  exact this.restrict_scalars ℝ

lemma ψ_smooth : ContDiffOn ℝ ⊤ ψ D := by
  have : ContDiffOn ℂ ⊤ ψ D := by
    unfold ψ
    exact (contDiffOn_id.sub contDiffOn_const).div
      (contDiffOn_const.sub (contDiffOn_id.div_const _)) (fun z hz => den2_ne hz)
  exact this.restrict_scalars ℝ

lemma φ_diffeo : IsDiffeoDisk φ := by
  refine ⟨φ_maps, ?_, ?_, φ_smooth, ψ, ψ_maps, fun x hx => ψφ hx, fun y hy => φψ hy, ψ_smooth⟩
  · intro x hx y hy hxy
    rw [← ψφ hx, ← ψφ hy, hxy]
  · intro y hy
    exact ⟨ψ y, ψ_maps hy, φψ hy⟩

lemma φ_re (z : ℂ) : (φ z).re = ((5 / 4) * z.re + (1 / 2) * (1 + normSq z)) / normSq (1 + z / 2) := by
  unfold φ
  rw [Complex.div_re, ← add_div]
  congr 1
  simp only [Complex.normSq_apply, add_re, add_im, div_re, div_im, one_re, one_im]
  norm_num
  ring

lemma re_pos_of {z : ℂ} (hz : z ∈ D) (h : -(2 / 5) < z.re) : 0 < (φ z).re := by
  rw [φ_re]
  apply div_pos _ (Complex.normSq_pos.mpr (den1_ne hz))
  nlinarith [Complex.normSq_nonneg z]

lemma re_lt_of {z : ℂ} (hz : z ∈ D) (h : (φ z).re < 0) : z.re < -(2 / 5) := by
  rw [φ_re] at h
  have hp := Complex.normSq_pos.mpr (den1_ne hz)
  have := (div_neg_iff.mp h)
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith
  · nlinarith [Complex.normSq_nonneg z]

lemma φ_x0 : φ (-(1 / 2)) = 0 := by unfold φ; norm_num

lemma x0_mem : (-(1 / 2) : ℂ) ∈ D := by rw [memD]; norm_num

lemma zero_mem : (0 : ℂ) ∈ D := by rw [memD]; norm_num

lemma punct_conn : IsConnected (D \ {0}) := by
  have h1 : IsConnected (Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    (isConnected_Ioc (by norm_num)).prod isConnected_univ
  have h2 : D \ {0} = (fun p : ℝ × ℝ => (p.1 : ℂ) * exp ((p.2 : ℂ) * I)) '' (Ioc (0 : ℝ) 1 ×ˢ univ) := by
    ext z
    simp only [mem_diff, mem_singleton_iff, mem_image, mem_prod, mem_Ioc, mem_univ, and_true,
      Prod.exists]
    constructor
    · rintro ⟨hz, hz0⟩
      refine ⟨‖z‖, arg z, ⟨norm_pos_iff.mpr hz0, memD.mp hz⟩, ?_⟩
      exact Complex.norm_mul_exp_arg_mul_I z
    · rintro ⟨r, θ, ⟨hr0, hr1⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [memD, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hr0]
        exact hr1
      · exact mul_ne_zero (by exact_mod_cast hr0.ne') (Complex.exp_ne_zero _)
  rw [h2]
  exact h1.image _ (by fun_prop)

lemma S_conn : IsConnected (D \ {(-(1 / 2) : ℂ)}) := by
  have h : D \ {(-(1 / 2) : ℂ)} = ψ '' (D \ {0}) := by
    ext x
    simp only [mem_diff, mem_singleton_iff, mem_image]
    constructor
    · rintro ⟨hx, hx0⟩
      refine ⟨φ x, ⟨φ_maps hx, ?_⟩, ψφ hx⟩
      intro h0
      apply hx0
      rw [← ψφ hx, h0, ← φ_x0, ψφ x0_mem]
    · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
      refine ⟨ψ_maps hy, ?_⟩
      intro h
      apply hy0
      rw [← φψ hy, h, φ_x0]
  rw [h]
  exact punct_conn.image _ (ψ_smooth.continuousOn.mono diff_subset)

noncomputable def V : Set ℂ := {z | -(2 / 5) < z.re ∧ z.re < 0 ∧ ‖z‖ < 1 / 2}

lemma V_open : IsOpen V := by
  have h1 : IsOpen {z : ℂ | -(2 / 5) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | z.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | ‖z‖ < 1 / 2} := isOpen_lt continuous_norm continuous_const
  exact h1.inter (h2.inter h3)

lemma V_pos : 0 < volume V := by
  apply V_open.measure_pos volume
  refine ⟨-(1 / 5), ?_, ?_, ?_⟩ <;> norm_num

lemma V_sub {z : ℂ} (hz : z ∈ V) : z ∈ D := by
  rw [memD]; linarith [hz.2.2]

end M4_355770

open M4_355770 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355770.main) := by
  intro H
  obtain ⟨h, hh, ⟨gmaps, ginj, -, -, -⟩, harea⟩ := H φ φ_diffeo
  set x0 : ℂ := -(1 / 2) with hx0
  have hzero : ∀ x ∈ D, h x = 0 → x = x0 := by
    intro x hx hx0'
    apply ginj hx x0_mem
    simp only [hx0', zero_smul, φ_x0, smul_zero]
  set S := D \ {x0} with hS
  have hne : ∀ x ∈ S, h x ≠ 0 := fun x hx h0 => hx.2 (hzero x hx.1 h0)
  have hcont : ContinuousOn h S := hh.continuousOn.mono diff_subset
  have key : ∀ p ∈ S, ∀ q ∈ S, 0 < h p → 0 < h q := by
    intro p hp q hq hpos
    by_contra hneg
    have hq' : h q < 0 := lt_of_le_of_ne (not_lt.mp hneg) (hne q hq)
    obtain ⟨x, hx, hx0'⟩ := S_conn.isPreconnected.intermediate_value hq hp hcont
      ⟨hq'.le, hpos.le⟩
    exact hne x hx hx0'
  have h0S : (0 : ℂ) ∈ S := ⟨zero_mem, by rw [mem_singleton_iff, hx0]; norm_num⟩
  -- the half disks
  set AR : Set ℂ := {z | 0 < z.re} ∩ D with hAR
  set AL : Set ℂ := {z | z.re < 0} ∩ D with hAL
  have hDm : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  have hARm : MeasurableSet AR :=
    (isOpen_lt continuous_const Complex.continuous_re).measurableSet.inter hDm
  have hALm : MeasurableSet AL :=
    (isOpen_lt Complex.continuous_re continuous_const).measurableSet.inter hDm
  have hARfin : volume AR ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) measure_closedBall_lt_top).ne
  have hALfin : volume AL ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) measure_closedBall_lt_top).ne
  have hsym : volume AL = volume AR := by
    have e : AL = (-1 : ℝ) • AR := by
      ext z
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      simp only [hAL, hAR, mem_inter_iff, mem_setOf_eq, memD]
      simp
    rw [e, Measure.addHaar_smul, Complex.finrank_real_complex]
    simp
  have hVm : MeasurableSet V := V_open.measurableSet
  have hVpos := V_pos
  rcases lt_or_gt_of_ne (hne 0 h0S) with hneg | hpos
  · -- h < 0 on S
    have hallneg : ∀ x ∈ S, h x < 0 := by
      intro x hx
      rcases lt_or_gt_of_ne (hne x hx) with hlt | hgt
      · exact hlt
      · exact absurd (key x hx 0 h0S hgt) (not_lt.mpr hneg.le)
    have hset : D ∩ (fun x => h x • φ x) ⁻¹' AR ⊆ AL \ V := by
      rintro x ⟨hx, hgx⟩
      have hre : 0 < h x * (φ x).re := by
        have := hgx.1
        simpa [Complex.smul_re] using this
      have hxS : x ∈ S := by
        refine ⟨hx, ?_⟩
        rintro rfl
        rw [φ_x0] at hre
        simp at hre
      have hφ : (φ x).re < 0 := by
        have := hallneg x hxS
        nlinarith
      have hlt := re_lt_of hx hφ
      refine ⟨⟨by simp only [mem_setOf_eq]; linarith, hx⟩, ?_⟩
      intro hV
      linarith [hV.1]
    have e1 := harea AR hARm inter_subset_right
    have hVsub : V ⊆ AL := fun z hz => ⟨hz.2.1, V_sub hz⟩
    have e2 : volume (AL \ V) = volume AL - volume V :=
      measure_diff hVsub hVm.nullMeasurableSet (measure_ne_top_of_subset hVsub hALfin)
    have hALpos : volume AL ≠ 0 := (lt_of_lt_of_le hVpos (measure_mono hVsub)).ne'
    have h3 : volume AL - volume V < volume AL := ENNReal.sub_lt_self hALfin hALpos hVpos.ne'
    have h4 : volume AR ≤ volume AL - volume V := by
      rw [← e1, ← e2]; exact measure_mono hset
    rw [hsym] at h3 h4
    exact absurd (lt_of_le_of_lt h4 h3) (lt_irrefl _)
  · -- h > 0 on S
    have hallpos : ∀ x ∈ S, 0 < h x := fun x hx => key 0 h0S x hx hpos
    have hset : AR ∪ V ⊆ D ∩ (fun x => h x • φ x) ⁻¹' AR := by
      intro x hx
      have hxD : x ∈ D := by
        rcases hx with hx | hx
        · exact hx.2
        · exact V_sub hx
      have hre : -(2 / 5) < x.re := by
        rcases hx with hx | hx
        · have := hx.1; simp only [mem_setOf_eq] at this; linarith
        · exact hx.1
      have hxS : x ∈ S := by
        refine ⟨hxD, ?_⟩
        rintro rfl
        norm_num at hre
      refine ⟨hxD, ?_, gmaps hxD⟩
      simp only [mem_setOf_eq, Complex.smul_re, smul_eq_mul]
      exact mul_pos (hallpos x hxS) (re_pos_of hxD hre)
    have e1 := harea AR hARm inter_subset_right
    have hdisj : Disjoint AR V := by
      rw [Set.disjoint_left]
      intro z hz hV
      have := hz.1; simp only [mem_setOf_eq] at this; linarith [hV.2.1]
    have e2 : volume (AR ∪ V) = volume AR + volume V := measure_union hdisj hVm
    have h3 : volume AR < volume AR + volume V := ENNReal.lt_add_right hARfin hVpos.ne'
    have h4 : volume AR + volume V ≤ volume AR := by
      rw [← e2]; conv_rhs => rw [← e1]
      exact measure_mono hset
    exact absurd (lt_of_lt_of_le h3 h4) (lt_irrefl _)
