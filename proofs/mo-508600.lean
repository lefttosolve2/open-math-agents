import OMAStatements.S_mo_508600
import Mathlib.Tactic

open OMA.S_mo_508600 MeasureTheory Set

private def clip (T t : ℝ) : ℝ := min T (max 0 t)

private theorem clip_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clip T t ∈ Icc 0 T :=
  ⟨le_min hT (le_max_left _ _), min_le_left _ _⟩

private theorem clip_eq {T t : ℝ} (ht : t ∈ Icc 0 T) : clip T t = t := by
  rw [clip, max_eq_right ht.1, min_eq_right ht.2]

private theorem continuous_clip (T : ℝ) : Continuous (clip T) :=
  continuous_const.min (continuous_const.max continuous_id)

private theorem monotone_clip (T : ℝ) : Monotone (clip T) := by
  intro x y h
  exact min_le_min le_rfl (max_le_max le_rfl h)

private theorem scaled_interval {r : ℝ} (hr : 0 ≤ r) :
    (fun s : ℝ => r * s) '' Icc 0 1 = Icc 0 r := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨mul_nonneg hr hs.1, by simpa using mul_le_mul_of_nonneg_left hs.2 hr⟩
  · intro hx
    rcases hr.eq_or_lt with h | h
    · have hr0 : r = 0 := h.symm
      have hx0 : x = 0 := le_antisymm (by simpa [hr0] using hx.2) hx.1
      subst x
      exact ⟨0, by simp, by simp⟩
    · refine ⟨x / r, ⟨div_nonneg hx.1 hr, (div_le_iff₀ h).2 ?_⟩, ?_⟩
      · simpa using hx.2
      · field_simp

private noncomputable def envelope (T : ℝ) (d : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (d '' Icc 0 (clip T t))

private theorem continuous_envelope {T : ℝ} {d : ℝ → ℝ} (hT : 0 ≤ T)
    (hd : ContinuousOn d (Icc 0 T)) : Continuous (envelope T d) := by
  let f : ℝ → ℝ → ℝ := fun t s => d (clip T (clip T t * s))
  have hcont : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := by
    refine hd.comp_continuous ((continuous_clip T).comp ?_) (fun x => clip_mem hT _)
    exact ((continuous_clip T).comp continuous_fst).mul continuous_snd
  have hs := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).continuous_sSup
    (f := f) hcont
  convert hs using 1
  ext t
  unfold envelope
  congr 1
  have hr := clip_mem hT t
  have hrescale : (fun s : ℝ => d (clip T t * s)) '' Icc 0 1 =
      d '' Icc 0 (clip T t) := by
    rw [← Set.image_image, scaled_interval hr.1]
  rw [← hrescale]
  apply Set.image_congr
  intro s hs
  have hm : clip T t * s ∈ Icc 0 T :=
    ⟨mul_nonneg hr.1 hs.1, (by simpa using mul_le_mul_of_nonneg_left hs.2 hr.1 :
        clip T t * s ≤ clip T t).trans hr.2⟩
  exact congrArg d (clip_eq hm).symm

private theorem envelope_properties {T : ℝ} {d : ℝ → ℝ} (hT : 0 ≤ T)
    (hd : ContinuousOn d (Icc 0 T)) (h0 : 0 ≤ d 0) :
    Monotone (envelope T d) ∧ (∀ t, 0 ≤ envelope T d t) ∧
      TailConstant T (envelope T d) ∧
      (∀ t ∈ Icc 0 T, d t ≤ envelope T d t) ∧ envelope T d 0 = d 0 := by
  have hc (t : ℝ) : IsCompact (d '' Icc 0 (clip T t)) := by
    apply isCompact_Icc.image_of_continuousOn
    exact hd.mono fun x hx => ⟨hx.1, hx.2.trans (clip_mem hT t).2⟩
  have hmem (t : ℝ) : d 0 ∈ d '' Icc 0 (clip T t) :=
    ⟨0, ⟨le_rfl, (clip_mem hT t).1⟩, rfl⟩
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hlast : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact csSup_le_csSup (hc y).bddAbove ⟨d 0, hmem x⟩
      (Set.image_mono fun x hx => ⟨hx.1, hx.2.trans (monotone_clip T hxy)⟩)
  · intro t
    exact h0.trans (le_csSup (hc t).bddAbove (hmem t))
  · intro t ht
    have hclip : clip T t = T := min_eq_left (ht.trans (le_max_right _ _))
    simp [envelope, hclip, clip_eq hlast]
  · intro t ht
    have hmember : d t ∈ d '' Icc 0 (clip T t) :=
      ⟨t, ⟨ht.1, (clip_eq ht).ge⟩, rfl⟩
    exact le_csSup (hc t).bddAbove hmember
  · simp [envelope, clip_eq hzero]

theorem OMA.solution : type_of% @OMA.S_mo_508600.main := by
  intro Ω inst μ z T δ hT hδ hz hp hb hc
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hle : z 0 ≤ᵐ[μ] peak z δ 0 := by
    filter_upwards [hb 0 hzero] with w hw
    exact le_csSup hw ⟨0, ⟨le_rfl, by simpa using hδ⟩, rfl⟩
  have hIntegralLe := integral_mono_ae (hz 0 hzero) (hp 0 hzero) hle
  have hiff := integral_eq_iff_of_ae_le (hz 0 hzero) (hp 0 hzero) hle
  have hh : 0 ≤ excess μ z δ 0 := sub_nonneg.mpr hIntegralLe
  have hstart : excess μ z δ 0 = 0 ↔ z 0 =ᵐ[μ] peak z δ 0 := by
    rw [excess, sub_eq_zero]
    exact ⟨fun h => hiff.mp h.symm, fun h => (hiff.mpr h).symm⟩
  constructor
  · obtain ⟨hm, hn, ht, hbound, hvalue⟩ := envelope_properties hT hc hh
    refine ⟨envelope T (excess μ z δ), continuous_envelope hT hc, hm, hn,
      ht, hbound, ?_⟩
    rwa [hvalue]
  · intro a b ha hb h
    have hel := h 0 hzero
    rw [ha, hb, one_mul, add_zero] at hel
    exact hiff.mp (le_antisymm hIntegralLe hel)
