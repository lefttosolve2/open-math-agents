import OMAStatements.S_mo_109799
import Mathlib

open Set Filter MeasureTheory OMA.S_mo_109799
open scoped Topology ENNReal

private lemma step_tendsto : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma step_antitone : Antitone (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
  intro a b hab
  apply one_div_le_one_div_of_le (by positivity)
  exact add_le_add_left (by exact_mod_cast hab) _

theorem OMA.solution : type_of% @OMA.S_mo_109799.main := by
  intro X _ K f g hK hf hg t
  let S := closedValues K f g
  let U := strictValues K f g
  let l (n : ℕ) := t - 1 / ((n : ℝ) + 1)
  let r (n : ℕ) := t + 1 / ((n : ℝ) + 1)
  have hl : Tendsto l atTop (𝓝 t) := by simpa [l] using tendsto_const_nhds.sub step_tendsto
  have hr : Tendsto r atTop (𝓝 t) := by simpa [r] using tendsto_const_nhds.add step_tendsto
  have hlt (n) : l n < t := sub_lt_self _ (by positivity)
  have hrt (n) : t < r n := lt_add_of_pos_right _ (by positivity)
  have hSS : Monotone S := fun _ _ h => image_mono (fun _ hx => ⟨hx.1, hx.2.trans h⟩)
  have hSU {a b : ℝ} (h : a < b) : S a ⊆ U b :=
    image_mono (fun _ hx => ⟨hx.1, lt_of_le_of_lt hx.2 h⟩)
  have hUU : Monotone U := fun _ _ h => image_mono (fun _ hx => ⟨hx.1, hx.2.trans_le h⟩)
  have hUS {a b : ℝ} (h : a ≤ b) : U a ⊆ S b :=
    image_mono (fun _ hx => ⟨hx.1, hx.2.le.trans h⟩)
  have hvU : volume (U t) = ⨆ n, volume (S (l n)) := by
    have he : U t = ⋃ n, S (l n) := by
      apply Subset.antisymm
      · rintro y ⟨x, hx, rfl⟩
        obtain ⟨n, hn⟩ := (hl.eventually (lt_mem_nhds (show g x < t from hx.2))).exists
        exact mem_iUnion.mpr ⟨n, x, ⟨hx.1, hn.le⟩, rfl⟩
      · exact iUnion_subset fun n => hSU (hlt n)
    rw [he]
    exact (show Monotone (fun n => S (l n)) from
      fun a b hab => hSS (sub_le_sub_left (step_antitone hab) _)).measure_iUnion
  have hvS : volume (S t) = ⨅ n, volume (S (r n)) := by
    have he : S t = ⋂ n, S (r n) := by
      apply Subset.antisymm (subset_iInter fun n => hSS (hrt n).le)
      intro y hy
      let F := K ∩ f ⁻¹' {y}
      have hF : IsCompact F := hK.inter_right (isClosed_singleton.preimage hf)
      have hFn : F.Nonempty := by
        obtain ⟨x, hx, heq⟩ := mem_iInter.mp hy 0
        exact ⟨x, hx.1, heq⟩
      obtain ⟨x, hx, hmin⟩ := hF.exists_isMinOn hFn hg.continuousOn
      have hxle : g x ≤ t := by
        apply ge_of_tendsto' hr
        intro n
        obtain ⟨z, hz, heq⟩ := mem_iInter.mp hy n
        exact (hmin (show z ∈ F from ⟨hz.1, heq⟩)).trans hz.2
      exact ⟨x, ⟨hx.1, hxle⟩, hx.2⟩
    have hcompact (s : ℝ) : IsCompact (S s) :=
      (hK.inter_right (isClosed_Iic.preimage hg)).image hf
    rw [he]
    exact (show Antitone (fun n => S (r n)) from
      fun a b hab => hSS (add_le_add_right (step_antitone hab) _)).measure_iInter
      (fun n => (hcompact _).isClosed.measurableSet.nullMeasurableSet)
      ⟨0, (hcompact _).measure_lt_top.ne⟩
  have hleft : Tendsto (fun s => volume (U s)) (𝓝[≤] t) (𝓝 (volume (U t))) := by
    apply tendsto_order.2
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · rw [hvU, lt_iSup_iff] at ha
      obtain ⟨n, hn⟩ := ha
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hlt n))] with s hs
      exact hn.trans_le (measure_mono (hSU hs))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (measure_mono (hUU hs)).trans_lt hb
  have hright : Tendsto (fun s => volume (U s)) (𝓝[>] t) (𝓝 (volume (S t))) := by
    apply tendsto_order.2
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ha.trans_le (measure_mono (hSU hs))
    · rw [hvS] at hb
      change (⨅ n, volume (S (r n))) < b at hb
      obtain ⟨n, hn⟩ := iInf_lt_iff.mp hb
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hrt n))] with s hs
      exact (measure_mono (hUS hs.le)).trans_lt hn
  change ContinuousAt (fun s => volume (U s)) t ↔ volume (U t) = volume (S t)
  constructor
  · intro h
    exact tendsto_nhds_unique (h.tendsto.mono_left nhdsWithin_le_nhds) hright
  · intro h
    rw [continuousAt_iff_continuous_left_right]
    refine ⟨hleft, continuousWithinAt_Ioi_iff_Ici.mp ?_⟩
    change Tendsto (fun s => volume (U s)) (𝓝[>] t) (𝓝 (volume (U t)))
    rwa [h]
