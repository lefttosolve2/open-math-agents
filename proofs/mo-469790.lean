import OMAStatements.S_mo_469790

open OMA.S_mo_469790 Set Filter
open scoped ContDiff Topology

namespace OMA.PositiveShift

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    {g : Coefficients n M} {T : ℝ} {u : ℝ → M → ℝ}

private lemma translate (h : PositiveHeat g 0 T u) (ε : ℝ) (he : 0 < ε) :
    SmoothInitialHeat g (T - ε) (fun s x => u (s + ε) x) := by
  have back {s : ℝ} (hs : s ∈ Ioo (-ε) (T - ε)) : s + ε ∈ Ioo 0 T := by
    rw [mem_Ioo] at hs ⊢
    constructor <;> linarith
  refine ⟨-ε, neg_neg_of_pos he, ?_, ?_⟩
  · intro x s hs
    obtain ⟨hp, heq⟩ := h.1 x (s + ε) (back hs)
    refine ⟨hp, ?_⟩
    rw [deriv_comp_add_const (fun t => u t x) ε s, heq]
    rfl
  · intro x
    let shift : ℝ × Coordinates n → ℝ × Coordinates n := fun p => (p.1 + ε, p.2)
    have hd : ContDiff ℝ ∞ shift :=
      (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    exact (h.2 x).comp hd.contDiffOn (fun _ hp => ⟨back hp.1, hp.2⟩)

private lemma slice (h : PositiveHeat g 0 T u) {ε : ℝ} (he : ε ∈ Ioo 0 T) (x : M) :
    ContDiffOn ℝ ∞ (chartValue (n := n) u x ε) (chartAt (Coordinates n) x).target := by
  have hd : ContDiff ℝ ∞ (fun z : Coordinates n => (ε,z)) :=
    contDiff_const.prodMk contDiff_id
  exact (h.2 x).comp hd.contDiffOn (fun _ hz => ⟨he,hz⟩)

private lemma closeLe {f b : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ContinuousAt f t) (hb : ContinuousAt b t)
    (hs : ∀ s ∈ Ioo 0 t, f s ≤ b s) : f t ≤ b t := by
  apply le_of_tendsto_of_tendsto (hf.continuousWithinAt (s := Iio t))
    (hb.continuousWithinAt (s := Iio t))
  filter_upwards [Ioo_mem_nhdsLT ht] with s h using hs s h

private lemma shiftLi (g : Coefficients n M) (p : ℝ → ℝ) (α : ℝ)
    (u : ℝ → M → ℝ) (x : M) (t s : ℝ) :
    liYauQuantity g p α (fun a y => u (a + (t - s)) y) x s s =
      liYauQuantity g p α u x t s := by
  unfold liYauQuantity
  rw [deriv_comp_add_const (fun a => p (u a x)) (t - s) s]
  have e : chartValue (n := n) (fun a y => p (u (a + (t - s)) y)) x s =
      chartValue (n := n) (fun a y => p (u a y)) x t := by
    funext z
    simp only [chartValue, add_sub_cancel]
  simp only [gradientNormSq, e, add_sub_cancel]

private lemma shiftHam (g : Coefficients n M) (c : ℝ → ℝ → ℝ)
    (u : ℝ → M → ℝ) (x : M) (t s : ℝ) (v : Coordinates n) :
    hamiltonQuantity g c (fun a y => u (a + (t - s)) y) x s s v =
      hamiltonQuantity g c u x t s v := by
  have e : chartValue (n := n) (fun a y => u (a + (t - s)) y) x s =
      chartValue (n := n) u x t := by
    funext z
    simp only [chartValue, add_sub_cancel]
  simp only [hamiltonQuantity, hessian, e, add_sub_cancel]

private lemma transfer (h : PositiveHeat g 0 T u) (c : ℝ → ℝ → ℝ)
    (hc : ∀ y > 0, ContinuousOn (fun s => c s y) (Ioi 0))
    (ha : ∀ T' w, SmoothInitialHeat g T' w → ∀ x t, t ∈ Ioo 0 T' → ∀ v,
      0 ≤ hamiltonQuantity g c w x t t v) (x : M) (t : ℝ) (ht : t ∈ Ioo 0 T)
    (v : Coordinates n) : 0 ≤ hamiltonQuantity g c u x t t v := by
  refine closeLe (f := fun _ => 0) (b := fun s => hamiltonQuantity g c u x t s v)
    ht.1 continuousAt_const ?_ ?_
  · have hct := (hc _ (h.1 x t ht).1).continuousAt (isOpen_Ioi.mem_nhds ht.1)
    let F : ℝ → ℝ := fun r => hamiltonQuantity g (fun _ _ => r) u x t t v
    have hf : Continuous F := by
      unfold F hamiltonQuantity
      fun_prop
    exact hf.continuousAt.comp hct
  · intro s hs
    rw [← shiftHam]
    exact ha _ _ (translate h (t - s) (sub_pos.mpr hs.2)) x s
      ⟨hs.1, by linarith [ht.2]⟩ v

end OMA.PositiveShift

open OMA.PositiveShift

theorem OMA.solution : type_of% @OMA.S_mo_469790.main := by
  intro n M _ _ g T u h
  refine ⟨fun ε he => ⟨translate h ε he.1, slice h he⟩, ?_, transfer h, ?_⟩
  · intro p α b hb ha x t ht
    refine closeLe (f := fun s => liYauQuantity g p α u x t s) ht.1
      (continuousAt_id.mul continuousAt_const) (hb.continuousAt (isOpen_Ioi.mem_nhds ht.1)) ?_
    intro s hs
    rw [← shiftLi]
    exact ha _ _ (translate h (t - s) (sub_pos.mpr hs.2)) x s
      ⟨hs.1, by linarith [ht.2]⟩
  · apply transfer h
    intro value _ s hs
    exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero two_ne_zero (ne_of_gt (show 0 < s from hs)))).continuousWithinAt
