import OMAStatements.S_mo_469790

open OMA.S_mo_469790
open Set Filter
open scoped ContDiff Topology

namespace OMA.P_mo_469790

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

theorem shiftHeat {g : Coefficients n M} {T : ℝ} {u : ℝ → M → ℝ}
    (h : PositiveHeat g 0 T u) {e : ℝ} (he : e ∈ Ioo 0 T) :
    SmoothInitialHeat g (T - e) (fun s x => u (s + e) x) := by
  refine ⟨-e, neg_neg_of_pos he.1, ?_, ?_⟩
  · intro x s hs
    have hse : s + e ∈ Ioo 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨hp, hEq⟩ := h.1 x (s + e) hse
    refine ⟨hp, ?_⟩
    rw [deriv_comp_add_const (fun r => u r x)]
    exact hEq
  · intro x
    have hs : ContDiff ℝ ∞ (fun p : ℝ × Coordinates n => (p.1 + e, p.2)) :=
      (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    apply (h.2 x).comp hs.contDiffOn
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩

theorem sliceSmooth {g : Coefficients n M} {T : ℝ} {u : ℝ → M → ℝ}
    (h : PositiveHeat g 0 T u) {e : ℝ} (he : e ∈ Ioo 0 T) (x : M) :
    ContDiffOn ℝ ∞ (chartValue (n := n) u x e) (chartAt (Coordinates n) x).target := by
  have hs : ContDiff ℝ ∞ (fun z : Coordinates n => (e, z)) :=
    contDiff_const.prodMk contDiff_id
  exact (h.2 x).comp hs.contDiffOn (fun _ hz => ⟨he, hz⟩)

theorem elapsedLimit {t : ℝ} (ht : 0 < t) {f b : ℝ → ℝ}
    (hf : ContinuousAt f t) (hb : ContinuousAt b t)
    (h : ∀ s ∈ Ioo 0 t, f s ≤ b s) : f t ≤ b t := by
  apply le_of_tendsto_of_tendsto
    (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t)))
    (hb.tendsto.mono_left nhdsWithin_le_nhds)
  have hpos : ∀ᶠ s in 𝓝[<] t, s ∈ Ioi (0 : ℝ) :=
    nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht)
  have hlt : ∀ᶠ s in 𝓝[<] t, s ∈ Iio t := self_mem_nhdsWithin
  filter_upwards [hpos, hlt] with s hs0 hst
  exact h s ⟨hs0, hst⟩

theorem transferHamilton {g : Coefficients n M} {T : ℝ} {u : ℝ → M → ℝ}
    (h : PositiveHeat g 0 T u) (c : ℝ → ℝ → ℝ)
    (hc : ∀ value > 0, ContinuousOn (fun s => c s value) (Ioi 0))
    (estimate : ∀ T' w, SmoothInitialHeat g T' w → ∀ x t, t ∈ Ioo 0 T' → ∀ v,
      0 ≤ hamiltonQuantity g c w x t t v)
    (x : M) (t : ℝ) (ht : t ∈ Ioo 0 T) (v : Coordinates n) :
    0 ≤ hamiltonQuantity g c u x t t v := by
  have hcAt : ContinuousAt (fun s => c s (u t x)) t :=
    (hc (u t x) (h.1 x t ht).1).continuousAt (isOpen_Ioi.mem_nhds ht.1)
  apply elapsedLimit ht.1 (f := fun _ => 0) (b := fun s => hamiltonQuantity g c u x t s v)
    continuousAt_const
  · unfold hamiltonQuantity
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (continuousAt_const.mul (continuousAt_const.add
      (hcAt.mul continuousAt_const))).tendsto
  · intro s hs
    have he : t - s ∈ Ioo 0 T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
    have hs' : s ∈ Ioo 0 (T - (t - s)) := ⟨hs.1, by linarith [ht.2]⟩
    have hst : s + (t - s) = t := by ring
    have H := estimate _ _ (shiftHeat h he) x s hs' v
    have hchart : chartValue (n := n) (fun r y => u (r + (t - s)) y) x s =
        chartValue (n := n) u x t := by
      funext z
      simp only [chartValue, hst]
    simpa only [hamiltonQuantity, hessian, hchart, hst] using H

end OMA.P_mo_469790

open OMA.P_mo_469790

theorem OMA.solution : type_of% @OMA.S_mo_469790.main := by
  intro n M _ _ g T u h
  refine ⟨fun e he => ⟨shiftHeat h he, sliceSmooth h he⟩, ?_, transferHamilton h, ?_⟩
  · intro potential α bound hb estimate x t ht
    apply elapsedLimit ht.1 (f := fun s => liYauQuantity g potential α u x t s)
      (b := bound)
    · unfold liYauQuantity
      fun_prop
    · exact hb.continuousAt (isOpen_Ioi.mem_nhds ht.1)
    · intro s hs
      have he : t - s ∈ Ioo 0 T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
      have hs' : s ∈ Ioo 0 (T - (t - s)) := ⟨hs.1, by linarith [ht.2]⟩
      have hst : s + (t - s) = t := by ring
      have H := estimate _ _ (shiftHeat h he) x s hs'
      have hchart : chartValue (n := n) (fun r y => potential (u (r + (t - s)) y)) x s =
          chartValue (n := n) (fun r y => potential (u r y)) x t := by
        funext z
        simp only [chartValue, hst]
      simpa only [liYauQuantity, gradientNormSq, hchart,
        deriv_comp_add_const (fun r => potential (u r x)), hst] using H
  · apply transferHamilton h
    intro value _ s hs
    have hs0 : (2 : ℝ) * s ≠ 0 := by
      exact ne_of_gt (mul_pos (by norm_num) hs)
    exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id) hs0).continuousWithinAt
