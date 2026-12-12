import OMAStatements.S_mo_469790
import Mathlib

/-!
For 0 < s < t < T, the forward translate of u by t - s is a positive heat solution on the
interval (-(t - s), T - (t - s)), hence has smooth initial data. Applying the smooth-data
estimate to this translate at time s gives the estimate for u at time t with elapsed time s.
The quantities are continuous in the elapsed time, so letting s increase to t gives the
estimate at elapsed time t. The last clause is the Hamilton clause for value / (2 * s).
-/

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_469790.main := by
  intro n M instT instC g T u hu
  have hshift : ∀ ε ∈ Ioo (0 : ℝ) T,
      OMA.S_mo_469790.SmoothInitialHeat g (T - ε) (fun s x => u (s + ε) x) := by
    intro ε hε
    obtain ⟨hε0, hεT⟩ := Set.mem_Ioo.1 hε
    refine ⟨-ε, by linarith, fun x t ht => ?_, fun x => ?_⟩
    · obtain ⟨ht1, ht2⟩ := Set.mem_Ioo.1 ht
      have h0 := hu.1 x (t + ε) (Set.mem_Ioo.2 ⟨by linarith, by linarith⟩)
      refine ⟨h0.1, ?_⟩
      have h1 : deriv (fun s => u (s + ε) x) t = deriv (fun s => u s x) (t + ε) :=
        deriv_comp_add_const (fun s => u s x) ε t
      have h2 : OMA.S_mo_469790.laplace g (fun s y => u (s + ε) y) x t =
          OMA.S_mo_469790.laplace g u x (t + ε) := rfl
      exact h1.trans (h0.2.trans h2.symm)
    · have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin n → ℝ) => (p.1 + ε, p.2))
          (Ioo (-ε) (T - ε) ×ˢ (chartAt (Fin n → ℝ) x).target) :=
        ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
      exact (hu.2 x).comp hf (fun p hp => by
        obtain ⟨hp1, hp2⟩ := Set.mem_prod.1 hp
        obtain ⟨hp3, hp4⟩ := Set.mem_Ioo.1 hp1
        exact Set.mem_prod.2 ⟨Set.mem_Ioo.2 ⟨by linarith, by linarith⟩, hp2⟩)
  have hC : ∀ correction : ℝ → ℝ → ℝ,
      (∀ value > 0, ContinuousOn (fun s => correction s value) (Ioi 0)) →
      (∀ T' w, OMA.S_mo_469790.SmoothInitialHeat g T' w → ∀ x t, t ∈ Ioo 0 T' → ∀ v,
        0 ≤ OMA.S_mo_469790.hamiltonQuantity g correction w x t t v) →
      ∀ x t, t ∈ Ioo 0 T → ∀ v,
        0 ≤ OMA.S_mo_469790.hamiltonQuantity g correction u x t t v := by
    intro corr hcont hyp x t ht v
    obtain ⟨ht0, htT⟩ := Set.mem_Ioo.1 ht
    have hval : 0 < u t x := (hu.1 x t ht).1
    have hG : ContinuousAt
        (fun s : ℝ => OMA.S_mo_469790.hamiltonQuantity g corr u x t s v) t := by
      have hon : ContinuousOn
          (fun s : ℝ => OMA.S_mo_469790.hamiltonQuantity g corr u x t s v) (Ioi 0) := by
        show ContinuousOn (fun s : ℝ => ∑ i, ∑ j, v i * v j *
          (OMA.S_mo_469790.hessian g u x t i j -
            OMA.S_mo_469790.partialIn (OMA.S_mo_469790.chartValue (n := n) u x t) i
                (OMA.S_mo_469790.center (n := n) x) *
              OMA.S_mo_469790.partialIn (OMA.S_mo_469790.chartValue (n := n) u x t) j
                (OMA.S_mo_469790.center (n := n) x) / u t x +
            corr s (u t x) * g x (OMA.S_mo_469790.center (n := n) x) i j)) (Ioi 0)
        exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
          continuousOn_const.mul
            (continuousOn_const.add ((hcont (u t x) hval).mul continuousOn_const))
      exact hon.continuousAt (Ioi_mem_nhds ht0)
    have hev : ∀ᶠ s in nhdsWithin t (Iio t),
        (0 : ℝ) ≤ OMA.S_mo_469790.hamiltonQuantity g corr u x t s v := by
      refine Filter.eventually_of_mem (Ioo_mem_nhdsLT ht0) fun s hs => ?_
      obtain ⟨hs0, hst⟩ := Set.mem_Ioo.1 hs
      have h := hyp (T - (t - s)) _
        (hshift (t - s) (Set.mem_Ioo.2 ⟨by linarith, by linarith⟩)) x s
        (Set.mem_Ioo.2 ⟨hs0, by linarith⟩) v
      have h' : 0 ≤ OMA.S_mo_469790.hamiltonQuantity g corr u x (s + (t - s)) s v := h
      have e2 : s + (t - s) = t := by ring
      rw [e2] at h'
      exact h'
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (hG.tendsto.mono_left nhdsWithin_le_nhds) hev
  refine ⟨fun ε hε => ⟨hshift ε hε, fun x => ?_⟩, ?_, hC, fun hyp => hC _ ?_ hyp⟩
  · have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Fin n → ℝ => (ε, z))
        (chartAt (Fin n → ℝ) x).target :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    exact (hu.2 x).comp hf (fun z hz => Set.mem_prod.2 ⟨hε, hz⟩)
  · intro pot α bound hb hyp x t ht
    obtain ⟨ht0, htT⟩ := Set.mem_Ioo.1 ht
    have hF : ContinuousAt
        (fun s : ℝ => OMA.S_mo_469790.liYauQuantity g pot α u x t s) t := by
      show ContinuousAt (fun s : ℝ => s *
        (OMA.S_mo_469790.gradientNormSq g (fun s' y => pot (u s' y)) x t -
          α * deriv (fun s' => pot (u s' x)) t)) t
      exact (continuous_id.mul continuous_const).continuousAt
    have hB : ContinuousAt bound t := hb.continuousAt (Ioi_mem_nhds ht0)
    have hev : ∀ᶠ s in nhdsWithin t (Iio t),
        OMA.S_mo_469790.liYauQuantity g pot α u x t s ≤ bound s := by
      refine Filter.eventually_of_mem (Ioo_mem_nhdsLT ht0) fun s hs => ?_
      obtain ⟨hs0, hst⟩ := Set.mem_Ioo.1 hs
      have h := hyp (T - (t - s)) _
        (hshift (t - s) (Set.mem_Ioo.2 ⟨by linarith, by linarith⟩)) x s
        (Set.mem_Ioo.2 ⟨hs0, by linarith⟩)
      have hd : deriv (fun s' => pot (u (s' + (t - s)) x)) s =
          deriv (fun s' => pot (u s' x)) (s + (t - s)) :=
        deriv_comp_add_const (fun s' => pot (u s' x)) (t - s) s
      have h' : s * (OMA.S_mo_469790.gradientNormSq g (fun s' y => pot (u s' y)) x
            (s + (t - s)) - α * deriv (fun s' => pot (u (s' + (t - s)) x)) s) ≤ bound s := h
      have e2 : s + (t - s) = t := by ring
      rw [hd, e2] at h'
      exact h'
    exact le_of_tendsto_of_tendsto (hF.tendsto.mono_left nhdsWithin_le_nhds)
      (hB.tendsto.mono_left nhdsWithin_le_nhds) hev
  · intro value _
    exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun s hs => mul_ne_zero two_ne_zero (Set.mem_Ioi.1 hs).ne')
