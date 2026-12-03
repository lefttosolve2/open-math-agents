import OMAStatements.S_arxiv_2008_08510
import Mathlib.Tactic

open Set Filter
open scoped Topology

namespace D7Negative2008

lemma no_two_roots (f : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hn : ∀ x ∈ Icc a b, f x = 0 → deriv f x < 0)
    (ha : f a = 0) (hb : f b = 0) : False := by
  have hf : ContinuousOn f (Icc a b) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hbelow : ∀ ⦃x⦄, x ∈ Icc a b → f x ≤ 0 :=
    image_le_of_deriv_right_lt_deriv_boundary (f' := deriv f)
      (B := fun _ => (0 : ℝ)) (B' := fun _ => (0 : ℝ)) hf
      (fun x hx => (hd x ⟨hx.1, hx.2.le⟩).hasDerivAt.hasDerivWithinAt)
      (by simpa [ha]) (fun x => hasDerivAt_const x 0)
      (fun x hx he => hn x ⟨hx.1, hx.2.le⟩ he)
  have he : ∀ᶠ t : ℝ in 𝓝[<] 0, 0 ≤ t⁻¹ • (f (b+t) - f b) := by
    have he' : ∀ᶠ t : ℝ in 𝓝[<] 0, a-b < t :=
      (eventually_gt_nhds (by linarith : a-b < (0 : ℝ))).filter_mono nhdsWithin_le_nhds
    filter_upwards [he', self_mem_nhdsWithin] with t ht hneg
    have htneg : t < 0 := hneg
    have hv := hbelow (x := b+t) ⟨by linarith, by linarith⟩
    change 0 ≤ t⁻¹ * (f (b+t) - f b)
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hneg.le) (by rw [hb]; linarith)
  have hz : 0 ≤ deriv f b :=
    ge_of_tendsto (hd b ⟨hab.le, le_rfl⟩).hasDerivAt.tendsto_slope_zero_left he
  exact (not_lt_of_ge hz) (hn b ⟨hab.le, le_rfl⟩ hb)

lemma unique_on_interval (f : ℝ → ℝ) (l u : ℝ)
    (hd : ∀ x ∈ Ioo l u, DifferentiableAt ℝ f x)
    (hn : ∀ x ∈ Ioo l u, f x = 0 → deriv f x < 0)
    (hex : ∃ x ∈ Ioo l u, f x = 0) : ∃! x, x ∈ Ioo l u ∧ f x = 0 := by
  have hnot : ∀ a b, a ∈ Ioo l u → b ∈ Ioo l u →
      f a = 0 → f b = 0 → a < b → False := by
    intro a b ha hb hfa hfb hab
    have hsub : Icc a b ⊆ Ioo l u :=
      fun x hx => ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩
    exact no_two_roots f a b hab (fun x hx => hd x (hsub hx))
      (fun x hx => hn x (hsub hx)) hfa hfb
  obtain ⟨a, ha, hfa⟩ := hex
  refine ⟨a, ⟨ha,hfa⟩, ?_⟩
  rintro x ⟨hx,hfx⟩
  rcases lt_trichotomy x a with hlt | heq | hgt
  · exact False.elim (hnot x a hx ha hfx hfa hlt)
  · exact heq
  · exact False.elim (hnot a x ha hx hfa hfx hgt)

lemma root :
    ∀ (b : ℝ) (f : ℝ → ℝ), ContDiffOn ℝ 1 f (Ioo 0 b) → f 0 ≠ 0 → f b ≠ 0 →
      (∃ x ∈ Ioo 0 b, f x = 0) →
      (∀ x ∈ Ioo 0 b, f x = 0 → deriv f x < 0) →
      ∃! x, x ∈ Ioo 0 b ∧ f x = 0 := by
  intro b f hc h0 hb hex hn
  apply unique_on_interval f 0 b _ hn hex
  intro x hx
  exact ((hc.differentiableOn (by simp)) x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)

end D7Negative2008

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_08510.main := D7Negative2008.root
