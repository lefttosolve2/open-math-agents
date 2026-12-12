import OMAStatements.S_mo_469790

open Filter Set
open scoped ContDiff Topology

namespace OMA.HeatKernelProof

open OMA.S_mo_469790

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

private theorem deriv_translate (f : ℝ → ℝ) (s ε : ℝ) :
    deriv (fun r => f (r + ε)) s = deriv f (s + ε) := by
  by_cases h : DifferentiableAt ℝ f (s + ε)
  · have htrans : HasDerivAt (fun r : ℝ => r + ε) 1 s := (hasDerivAt_id s).add_const ε
    simpa only [Function.comp_def, mul_one] using (h.hasDerivAt.comp s htrans).deriv
  · have h' : ¬ DifferentiableAt ℝ (fun r => f (r + ε)) s :=
      fun hf => h (differentiableAt_comp_add_const.mp hf)
    rw [deriv_zero_of_not_differentiableAt h', deriv_zero_of_not_differentiableAt h]

private theorem shiftHeat (g : Coefficients n M) (u : ℝ → M → ℝ)
    {T : ℝ} (hu : PositiveHeat g 0 T u) (ε : ℝ) :
    PositiveHeat g (-ε) (T - ε) (fun s x => u (s + ε) x) := by
  constructor
  · intro x s hs
    have hl : -ε < s := hs.1
    have hr : s < T - ε := hs.2
    obtain ⟨hp, he⟩ := hu.1 x (s + ε) ⟨by linarith, by linarith⟩
    exact ⟨hp, (deriv_translate _ _ _).trans he⟩
  · intro x
    have hsmooth : ContDiff ℝ ∞ (fun p : ℝ × Coordinates n => (p.1 + ε, p.2)) := by
      fun_prop
    apply (hu.2 x).comp hsmooth.contDiffOn
    intro p hp
    have hl : -ε < p.1 := hp.1.1
    have hr : p.1 < T - ε := hp.1.2
    exact ⟨⟨by linarith, by linarith⟩, hp.2⟩

private theorem elapsedLimit (t : ℝ) (ht : 0 < t) :
    ∀ᶠ s in 𝓝[<] t, s ∈ Ioi (0 : ℝ) ∧ s < t := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin] with s hp hs
  exact ⟨hp, hs⟩

private theorem tendsto_from_positive_left {f : ℝ → ℝ} {t : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (ht : 0 < t) : Tendsto f (𝓝[<] t) (𝓝 (f t)) :=
  (hf t ht).tendsto.mono_left
    (nhdsWithin_le_of_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)))

private theorem liYau_translate (g : Coefficients n M) (potential : ℝ → ℝ) (α : ℝ)
    (u : ℝ → M → ℝ) (x : M) (s ε : ℝ) :
    liYauQuantity g potential α (fun r y => u (r + ε) y) x s s =
      liYauQuantity g potential α u x (s + ε) s := by
  unfold liYauQuantity
  rw [deriv_translate (fun r => potential (u r x)) s ε]
  rfl

private theorem hamiltonContinuous (g : Coefficients n M) (correction : ℝ → ℝ → ℝ)
    (u : ℝ → M → ℝ) (x : M) (t : ℝ) (v : Coordinates n)
    (hc : ContinuousOn (fun s => correction s (u t x)) (Ioi 0)) :
    ContinuousOn (fun s => hamiltonQuantity g correction u x t s v) (Ioi 0) := by
  classical
  unfold hamiltonQuantity
  apply continuousOn_finsetSum _ fun i _ => ?_
  apply continuousOn_finsetSum _ fun j _ => ?_
  exact continuousOn_const.mul (continuousOn_const.add (hc.mul continuousOn_const))

private theorem transferLiYau (g : Coefficients n M) (u : ℝ → M → ℝ) {T : ℝ}
    (hu : PositiveHeat g 0 T u) (potential : ℝ → ℝ) (α : ℝ) (bound : ℝ → ℝ)
    (hbound : ContinuousOn bound (Ioi 0))
    (hsmooth : ∀ T' w, SmoothInitialHeat g T' w → ∀ x t, t ∈ Ioo 0 T' →
      liYauQuantity g potential α w x t t ≤ bound t)
    (x : M) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    liYauQuantity g potential α u x t t ≤ bound t := by
  have hquantity : Continuous (fun s => liYauQuantity g potential α u x t s) := by
    unfold liYauQuantity
    exact continuous_id.mul continuous_const
  apply le_of_tendsto_of_tendsto hquantity.continuousAt.continuousWithinAt.tendsto
    (tendsto_from_positive_left hbound ht.1)
  filter_upwards [elapsedLimit t ht.1] with s hs
  have hε : 0 < t - s := sub_pos.mpr hs.2
  have hsT : s < T - (t - s) := by linarith [ht.2]
  have h := hsmooth _ (fun r y => u (r + (t - s)) y)
    ⟨-(t - s), neg_neg_of_pos hε, shiftHeat g u hu _⟩ x s ⟨hs.1, hsT⟩
  rwa [liYau_translate, show s + (t - s) = t by ring] at h

private theorem transferHamilton (g : Coefficients n M) (u : ℝ → M → ℝ) {T : ℝ}
    (hu : PositiveHeat g 0 T u) (correction : ℝ → ℝ → ℝ)
    (hc : ∀ value > 0, ContinuousOn (fun s => correction s value) (Ioi 0))
    (hsmooth : ∀ T' w, SmoothInitialHeat g T' w → ∀ x t, t ∈ Ioo 0 T' → ∀ v,
      0 ≤ hamiltonQuantity g correction w x t t v)
    (x : M) (t : ℝ) (ht : t ∈ Ioo 0 T) (v : Coordinates n) :
    0 ≤ hamiltonQuantity g correction u x t t v := by
  have hcont := hamiltonContinuous g correction u x t v (hc _ (hu.1 x t ht).1)
  apply ge_of_tendsto (tendsto_from_positive_left hcont ht.1)
  filter_upwards [elapsedLimit t ht.1] with s hs
  have hε : 0 < t - s := sub_pos.mpr hs.2
  have hsT : s < T - (t - s) := by linarith [ht.2]
  have h := hsmooth _ (fun r y => u (r + (t - s)) y)
    ⟨-(t - s), neg_neg_of_pos hε, shiftHeat g u hu _⟩ x s ⟨hs.1, hsT⟩ v
  change 0 ≤ hamiltonQuantity g correction u x (s + (t - s)) s v at h
  rwa [show s + (t - s) = t by ring] at h

end OMA.HeatKernelProof

open OMA.S_mo_469790 OMA.HeatKernelProof

theorem OMA.solution : type_of% @OMA.S_mo_469790.main := by
  intro n M _ _ g T u hu
  refine ⟨?_, transferLiYau g u hu, transferHamilton g u hu, ?_⟩
  · intro ε hε
    refine ⟨⟨-ε, neg_neg_of_pos hε.1, shiftHeat g u hu ε⟩, ?_⟩
    intro x
    have hsmooth : ContDiff ℝ ∞ (fun z : Coordinates n => (ε, z)) := by fun_prop
    exact (hu.2 x).comp hsmooth.contDiffOn (fun _ hz => ⟨hε, hz⟩)
  · apply transferHamilton g u hu
    intro value _
    exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun s hs => mul_ne_zero (by norm_num) (ne_of_gt (show 0 < s from hs)))
