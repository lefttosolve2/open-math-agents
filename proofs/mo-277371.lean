import OMAStatements.S_mo_277371
import Mathlib

/-!
Vertical translations are isometries forming a flow, and they act transitively on each vertical
line. Conversely an isometry of the half-plane cannot increase the real part: the points
(re z / (n + 2), im z) form a Cauchy sequence tending to the boundary; their images form a Cauchy
sequence whose limit stays at distance at most re z from f z, hence lies inside the half-plane if
re (f z) > re z, and pulling back by the inverse isometry the first sequence would converge inside
the half-plane, a contradiction. Applying this to f and its inverse gives re (f z) = re z.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_277371.main := by
  have h1 : ∀ t : ℝ, Isometry (OMA.S_mo_277371.flow t) := by
    intro t
    refine Isometry.of_dist_eq fun x y => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq]
    show dist (x.val + (t : ℂ) * Complex.I) (y.val + (t : ℂ) * Complex.I) = dist x.val y.val
    exact dist_add_right _ _ _
  have h2 : ∀ z : OMA.S_mo_277371.H, OMA.S_mo_277371.flow 0 z = z := by
    intro z
    apply Subtype.ext
    show z.val + ((0 : ℝ) : ℂ) * Complex.I = z.val
    simp
  have h3 : ∀ (s t : ℝ) (z : OMA.S_mo_277371.H),
      OMA.S_mo_277371.flow (s + t) z = OMA.S_mo_277371.flow s (OMA.S_mo_277371.flow t z) := by
    intro s t z
    apply Subtype.ext
    show z.val + ((s + t : ℝ) : ℂ) * Complex.I = z.val + (t : ℂ) * Complex.I + (s : ℂ) * Complex.I
    push_cast
    ring
  have key : ∀ (f : OMA.S_mo_277371.H ≃ᵢ OMA.S_mo_277371.H) (z : OMA.S_mo_277371.H),
      ¬ (z.val.re < (f z).val.re) := by
    intro f z hlt
    have hpos : ∀ n : ℕ,
        0 < (((z.val.re / ((n : ℝ) + 2) : ℝ) : ℂ) + (⟨0, z.val.im⟩ : ℂ)).re := fun n => by
      show 0 < z.val.re / ((n : ℝ) + 2) + 0
      rw [add_zero]
      exact div_pos z.2 (by positivity)
    obtain ⟨x, hx⟩ : ∃ x : ℕ → OMA.S_mo_277371.H, ∀ n,
        (x n).val = ((z.val.re / ((n : ℝ) + 2) : ℝ) : ℂ) + (⟨0, z.val.im⟩ : ℂ) :=
      ⟨fun n => ⟨_, hpos n⟩, fun _ => rfl⟩
    have hlim : Tendsto (fun n : ℕ => z.val.re / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop)
    have hlim2 : Tendsto (fun n : ℕ => ((z.val.re / ((n : ℝ) + 2) : ℝ) : ℂ) + (⟨0, z.val.im⟩ : ℂ))
        atTop (𝓝 (((0 : ℝ) : ℂ) + (⟨0, z.val.im⟩ : ℂ))) :=
      ((Complex.continuous_ofReal.tendsto 0).comp hlim).add tendsto_const_nhds
    have hxt : Tendsto (fun n => (x n).val) atTop (𝓝 (((0 : ℝ) : ℂ) + (⟨0, z.val.im⟩ : ℂ))) := by
      have e : (fun n => (x n).val) =
          fun n : ℕ => ((z.val.re / ((n : ℝ) + 2) : ℝ) : ℂ) + (⟨0, z.val.im⟩ : ℂ) := funext hx
      rw [e]
      exact hlim2
    have hxc : CauchySeq (fun n => (x n).val) := hxt.cauchySeq
    have hy : CauchySeq (fun n => (f (x n)).val) := by
      rw [Metric.cauchySeq_iff] at hxc ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hxc ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [← Subtype.dist_eq, f.dist_eq, Subtype.dist_eq]
      exact hN m hm n hn
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hy
    have hd : ∀ n, dist (f z).val (f (x n)).val ≤ z.val.re := by
      intro n
      rw [← Subtype.dist_eq, f.dist_eq, Subtype.dist_eq, Complex.dist_eq]
      have he : z.val - (x n).val = ((z.val.re - z.val.re / ((n : ℝ) + 2) : ℝ) : ℂ) := by
        rw [hx n]
        apply Complex.ext <;> simp
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have ha : 0 ≤ z.val.re / ((n : ℝ) + 2) := div_nonneg z.2.le (by positivity)
      have hb : z.val.re / ((n : ℝ) + 2) ≤ z.val.re :=
        div_le_self z.2.le (by linarith [n.cast_nonneg (α := ℝ)])
      constructor <;> linarith [z.2]
    have hcd : dist (f z).val c ≤ z.val.re := le_of_tendsto' (tendsto_const_nhds.dist hc) hd
    have hcre : 0 < c.re := by
      have h1 := Complex.re_le_norm ((f z).val - c)
      rw [Complex.sub_re, ← Complex.dist_eq] at h1
      linarith
    have hfx : Tendsto (fun n => f (x n)) atTop (𝓝 (⟨c, hcre⟩ : OMA.S_mo_277371.H)) :=
      tendsto_subtype_rng.2 hc
    have hxs : Tendsto x atTop (𝓝 (f.symm ⟨c, hcre⟩)) := by
      have h := (f.symm.continuous.tendsto _).comp hfx
      have e : (f.symm ∘ fun n => f (x n)) = x := funext fun n => f.symm_apply_apply (x n)
      rw [e] at h
      exact h
    have hxv : Tendsto (fun n => (x n).val) atTop (𝓝 (f.symm ⟨c, hcre⟩).val) :=
      tendsto_subtype_rng.1 hxs
    have heq := tendsto_nhds_unique hxv hxt
    have hp := (f.symm ⟨c, hcre⟩).2
    rw [heq] at hp
    simp at hp
  have h4 : ∀ z w : OMA.S_mo_277371.H,
      (∃ f : OMA.S_mo_277371.H ≃ᵢ OMA.S_mo_277371.H, f z = w) ↔ z.val.re = w.val.re := by
    intro z w
    constructor
    · rintro ⟨f, rfl⟩
      have a := key f z
      have b := key f.symm (f z)
      rw [f.symm_apply_apply] at b
      rw [not_lt] at a b
      exact le_antisymm b a
    · intro hre
      refine ⟨IsometryEquiv.mk' (OMA.S_mo_277371.flow (w.val.im - z.val.im))
        (OMA.S_mo_277371.flow (-(w.val.im - z.val.im))) (fun x => ?_) (h1 _), ?_⟩
      · rw [← h3, add_neg_cancel, h2]
      · apply Subtype.ext
        show z.val + ((w.val.im - z.val.im : ℝ) : ℂ) * Complex.I = w.val
        apply Complex.ext
        · simp [hre]
        · simp
  have h5 : ∀ z : OMA.S_mo_277371.H, ∃ w : OMA.S_mo_277371.H,
      z.val.im = w.val.im ∧ ¬ (∃ f : OMA.S_mo_277371.H ≃ᵢ OMA.S_mo_277371.H, f z = w) := by
    intro z
    refine ⟨⟨z.val + 1, ?_⟩, ?_, ?_⟩
    · rw [Complex.add_re, Complex.one_re]
      linarith [z.2]
    · show z.val.im = (z.val + 1).im
      simp
    · rintro ⟨f, hf⟩
      have h : z.val.re = (z.val + 1).re := (h4 z _).1 ⟨f, hf⟩
      rw [Complex.add_re, Complex.one_re] at h
      linarith
  exact ⟨h1, h2, h3, h4, h5⟩
