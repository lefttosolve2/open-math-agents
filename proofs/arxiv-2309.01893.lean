import OMAStatements.S_arxiv_2309_01893

/-!
# Proof of arxiv-2309.01893

Proves Lemma 4.5 (the horizontal cutting lemma) of Hsiao, Lo, and Wang:
two continuous strictly monotone functions `g₁` on `[y₁, y₂]` and `g₂` on `[x₁, x₂]`
with matching endpoint values `g₁ y₁ = g₂ x₁` and `g₁ y₂ = g₂ x₂` must both be strictly
increasing or both strictly decreasing (using `f (x₁, y₁) * f (x₂, y₂) < 0` to rule out
degenerate endpoints), yielding a continuous section `φ : [x₁, x₂] → [y₁, y₂]` with
`g₁ (φ x) = g₂ x`. Applying the intermediate value theorem to `x ↦ f (x, φ x)` gives
an interior point `(x, φ x) ∈ (x₁, x₂) × (y₁, y₂)` with `f (x, φ x) = 0`.
-/

namespace OMA.P_arxiv_2309_01893

open Set Filter Topology

private lemma solve_both_mono (f : ℝ × ℝ → ℝ) (g₁ g₂ : ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ)
    (hx_le : x₁ ≤ x₂) (hy_le : y₁ ≤ y₂) (hf : Continuous f)
    (hg₁c : ContinuousOn g₁ (Icc y₁ y₂)) (hg₂c : ContinuousOn g₂ (Icc x₁ x₂))
    (hg₁m : StrictMonoOn g₁ (Icc y₁ y₂)) (hg₂m : StrictMonoOn g₂ (Icc x₁ x₂))
    (h1 : g₁ y₁ = g₂ x₁) (h2 : g₁ y₂ = g₂ x₂)
    (hprod : f (x₁, y₁) * f (x₂, y₂) < 0) :
    ∃ x ∈ Ioo x₁ x₂, ∃ y ∈ Ioo y₁ y₂, f (x, y) = 0 ∧ g₂ x - g₁ y = 0 := by
  have hneq : (x₁, y₁) ≠ (x₂, y₂) := by
    intro heq
    rw [heq] at hprod
    nlinarith [mul_self_nonneg (f (x₂, y₂))]
  have hx_lt : x₁ < x₂ := by
    rcases lt_or_eq_of_le hx_le with hlt | rfl
    · exact hlt
    · exfalso
      have hy_eq : y₁ = y₂ := hg₁m.injOn ⟨le_rfl, hy_le⟩ ⟨hy_le, le_rfl⟩ (h1.trans h2.symm)
      exact hneq (Prod.ext rfl hy_eq)
  have hy_lt : y₁ < y₂ := by
    rcases lt_or_eq_of_le hy_le with hlt | rfl
    · exact hlt
    · exfalso
      have hx_eq : x₁ = x₂ := hg₂m.injOn ⟨le_rfl, hx_le⟩ ⟨hx_le, le_rfl⟩ (h1.symm.trans h2)
      exact hneq (Prod.ext hx_eq rfl)
  have hex : ∀ x : ℝ, x ∈ Icc x₁ x₂ → ∃ y : ℝ, y ∈ Icc y₁ y₂ ∧ g₁ y = g₂ x := by
    intro x hx
    have hlow : g₁ y₁ ≤ g₂ x := by
      rw [h1]
      exact hg₂m.monotoneOn ⟨le_rfl, hx_le⟩ hx hx.1
    have hhigh : g₂ x ≤ g₁ y₂ := by
      rw [h2]
      exact hg₂m.monotoneOn hx ⟨hx_le, le_rfl⟩ hx.2
    exact intermediate_value_Icc hy_le hg₁c ⟨hlow, hhigh⟩
  classical
  let φ : ℝ → ℝ := fun x => if hx : x ∈ Icc x₁ x₂ then Classical.choose (hex x hx) else y₁
  have hφ_mem : ∀ x ∈ Icc x₁ x₂, φ x ∈ Icc y₁ y₂ := fun x hx => by
    dsimp [φ]
    rw [dif_pos hx]
    exact (Classical.choose_spec (hex x hx)).1
  have hφ_eq : ∀ x ∈ Icc x₁ x₂, g₁ (φ x) = g₂ x := fun x hx => by
    dsimp [φ]
    rw [dif_pos hx]
    exact (Classical.choose_spec (hex x hx)).2
  have hφ_x₁ : φ x₁ = y₁ := by
    apply hg₁m.injOn (hφ_mem x₁ ⟨le_rfl, hx_le⟩) ⟨le_rfl, hy_le⟩
    rw [hφ_eq x₁ ⟨le_rfl, hx_le⟩, h1]
  have hφ_x₂ : φ x₂ = y₂ := by
    apply hg₁m.injOn (hφ_mem x₂ ⟨hx_le, le_rfl⟩) ⟨hy_le, le_rfl⟩
    rw [hφ_eq x₂ ⟨hx_le, le_rfl⟩, h2]
  have hφ_cont : ContinuousOn φ (Icc x₁ x₂) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    have hlow_ev : ∀ᶠ x' in 𝓝[Icc x₁ x₂] x, φ x - ε < φ x' := by
      rcases eq_or_lt_of_le (hφ_mem x hx).1 with hbot | hgt
      · refine Filter.eventually_of_mem self_mem_nhdsWithin fun x' hx' => ?_
        have hge := (hφ_mem x' hx').1
        linarith
      · let u := max y₁ (φ x - ε / 2)
        have hu_mem : u ∈ Icc y₁ y₂ := by
          refine ⟨le_max_left _ _, max_le hy_le ?_⟩
          have := (hφ_mem x hx).2
          linarith
        have hu_lt : u < φ x := max_lt hgt (by linarith)
        have hgu_lt : g₁ u < g₂ x := by
          rw [← hφ_eq x hx]
          exact hg₁m hu_mem (hφ_mem x hx) hu_lt
        have hcont_x : Tendsto g₂ (𝓝[Icc x₁ x₂] x) (𝓝 (g₂ x)) := hg₂c x hx
        have hev : ∀ᶠ x' in 𝓝[Icc x₁ x₂] x, g₁ u < g₂ x' :=
          hcont_x.eventually (Ioi_mem_nhds hgu_lt)
        refine hev.mp (Filter.eventually_of_mem self_mem_nhdsWithin fun x' hx' hlt => ?_)
        have hlt_φ : u < φ x' := by
          by_contra hle
          push Not at hle
          have hle_g := hg₁m.monotoneOn (hφ_mem x' hx') hu_mem hle
          rw [hφ_eq x' hx'] at hle_g
          linarith
        have : φ x - ε / 2 ≤ u := le_max_right _ _
        linarith
    have hhigh_ev : ∀ᶠ x' in 𝓝[Icc x₁ x₂] x, φ x' < φ x + ε := by
      rcases eq_or_lt_of_le (hφ_mem x hx).2 with htop | hlt
      · refine Filter.eventually_of_mem self_mem_nhdsWithin fun x' hx' => ?_
        have hle := (hφ_mem x' hx').2
        linarith
      · let v := min y₂ (φ x + ε / 2)
        have hv_mem : v ∈ Icc y₁ y₂ := by
          refine ⟨le_min hy_le ?_, min_le_left _ _⟩
          have := (hφ_mem x hx).1
          linarith
        have hlt_v : φ x < v := lt_min hlt (by linarith)
        have hgv_gt : g₂ x < g₁ v := by
          rw [← hφ_eq x hx]
          exact hg₁m (hφ_mem x hx) hv_mem hlt_v
        have hcont_x : Tendsto g₂ (𝓝[Icc x₁ x₂] x) (𝓝 (g₂ x)) := hg₂c x hx
        have hev : ∀ᶠ x' in 𝓝[Icc x₁ x₂] x, g₂ x' < g₁ v :=
          hcont_x.eventually (Iio_mem_nhds hgv_gt)
        refine hev.mp (Filter.eventually_of_mem self_mem_nhdsWithin fun x' hx' hlt' => ?_)
        have hlt_φ : φ x' < v := by
          by_contra hge
          push Not at hge
          have hge_g := hg₁m.monotoneOn hv_mem (hφ_mem x' hx') hge
          rw [hφ_eq x' hx'] at hge_g
          linarith
        have : v ≤ φ x + ε / 2 := min_le_right _ _
        linarith
    have hboth : ∀ᶠ x' in 𝓝[Icc x₁ x₂] x, dist (φ x') (φ x) < ε := by
      refine (hlow_ev.and hhigh_ev).mono fun x' ⟨hl, hh⟩ => ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hboth
    exact ⟨δ, hδ_pos, fun x' hx' hdist => hδ ⟨hdist, hx'⟩⟩
  have hcomp : ContinuousOn (fun x => f (x, φ x)) (Icc x₁ x₂) :=
    hf.comp_continuousOn (continuousOn_id.prodMk hφ_cont)
  have hfa_fb : f (x₁, φ x₁) * f (x₂, φ x₂) < 0 := by
    simpa [hφ_x₁, hφ_x₂] using hprod
  have hne1 : f (x₁, φ x₁) ≠ 0 := fun h => by
    rw [h, zero_mul] at hfa_fb
    exact lt_irrefl _ hfa_fb
  have hne2 : f (x₂, φ x₂) ≠ 0 := fun h => by
    rw [h, mul_zero] at hfa_fb
    exact lt_irrefl _ hfa_fb
  have hx0_mem : ∃ x ∈ Icc x₁ x₂, f (x, φ x) = 0 := by
    rcases lt_or_gt_of_ne hne1 with hneg | hpos
    · have h2pos : 0 < f (x₂, φ x₂) := by nlinarith
      exact intermediate_value_Icc hx_le hcomp ⟨hneg.le, h2pos.le⟩
    · have h2neg : f (x₂, φ x₂) < 0 := by nlinarith
      have hcomp_neg : ContinuousOn (fun x => -f (x, φ x)) (Icc x₁ x₂) := hcomp.neg
      have hzero : (0 : ℝ) ∈ (fun x => -f (x, φ x)) '' Icc x₁ x₂ :=
        intermediate_value_Icc hx_le hcomp_neg ⟨by linarith, by linarith⟩
      obtain ⟨x, hx, hzx⟩ := hzero
      exact ⟨x, hx, by linarith⟩
  obtain ⟨x, hx_icc, hx_zero⟩ := hx0_mem
  have hx_ne1 : x ≠ x₁ := by
    rintro rfl
    exact hne1 hx_zero
  have hx_ne2 : x ≠ x₂ := by
    rintro rfl
    exact hne2 hx_zero
  have hx_ioo : x ∈ Ioo x₁ x₂ :=
    ⟨lt_of_le_of_ne hx_icc.1 hx_ne1.symm, lt_of_le_of_ne hx_icc.2 hx_ne2⟩
  have hy_ioo : φ x ∈ Ioo y₁ y₂ := by
    have hlt1 : g₁ y₁ < g₁ (φ x) := by
      rw [h1, hφ_eq x hx_icc]
      exact hg₂m ⟨le_rfl, hx_le⟩ hx_icc hx_ioo.1
    have hlt2 : g₁ (φ x) < g₁ y₂ := by
      rw [h2, hφ_eq x hx_icc]
      exact hg₂m hx_icc ⟨hx_le, le_rfl⟩ hx_ioo.2
    have hne_y1 : φ x ≠ y₁ := fun h => by rw [h] at hlt1; exact lt_irrefl _ hlt1
    have hne_y2 : φ x ≠ y₂ := fun h => by rw [h] at hlt2; exact lt_irrefl _ hlt2
    exact ⟨lt_of_le_of_ne (hφ_mem x hx_icc).1 hne_y1.symm,
      lt_of_le_of_ne (hφ_mem x hx_icc).2 hne_y2⟩
  exact ⟨x, hx_ioo, φ x, hy_ioo, hx_zero, by rw [hφ_eq x hx_icc, sub_self]⟩

end OMA.P_arxiv_2309_01893

open OMA.S_arxiv_2309_01893 OMA.P_arxiv_2309_01893 Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01893.main := by
  intro f g₁ g₂ x₁ x₂ y₁ y₂ hx_le hy_le hf hg₁c hg₂c hg₁_sa hg₂_sa h1 h2 hprod
  have hneq : (x₁, y₁) ≠ (x₂, y₂) := by
    intro heq
    rw [heq] at hprod
    nlinarith [mul_self_nonneg (f (x₂, y₂))]
  have hinj1 : InjOn g₁ (Icc y₁ y₂) := by
    rcases hg₁_sa with h | h
    · exact h.injOn
    · exact h.injOn
  have hinj2 : InjOn g₂ (Icc x₁ x₂) := by
    rcases hg₂_sa with h | h
    · exact h.injOn
    · exact h.injOn
  have hx_lt : x₁ < x₂ := by
    rcases lt_or_eq_of_le hx_le with hlt | rfl
    · exact hlt
    · exfalso
      exact hneq (Prod.ext rfl (hinj1 ⟨le_rfl, hy_le⟩ ⟨hy_le, le_rfl⟩ (h1.trans h2.symm)))
  have hy_lt : y₁ < y₂ := by
    rcases lt_or_eq_of_le hy_le with hlt | rfl
    · exact hlt
    · exfalso
      exact hneq (Prod.ext (hinj2 ⟨le_rfl, hx_le⟩ ⟨hx_le, le_rfl⟩ (h1.symm.trans h2)) rfl)
  rcases hg₁_sa with hg₁m | hg₁a <;> rcases hg₂_sa with hg₂m | hg₂a
  · exact solve_both_mono f g₁ g₂ x₁ x₂ y₁ y₂ hx_le hy_le hf hg₁c hg₂c hg₁m hg₂m h1 h2 hprod
  · exfalso
    have hlt1 : g₁ y₁ < g₁ y₂ := hg₁m ⟨le_rfl, hy_le⟩ ⟨hy_le, le_rfl⟩ hy_lt
    have hlt2 : g₂ x₂ < g₂ x₁ := hg₂a ⟨le_rfl, hx_le⟩ ⟨hx_le, le_rfl⟩ hx_lt
    linarith
  · exfalso
    have hlt1 : g₁ y₂ < g₁ y₁ := hg₁a ⟨le_rfl, hy_le⟩ ⟨hy_le, le_rfl⟩ hy_lt
    have hlt2 : g₂ x₁ < g₂ x₂ := hg₂m ⟨le_rfl, hx_le⟩ ⟨hx_le, le_rfl⟩ hx_lt
    linarith
  · obtain ⟨x, hx, y, hy, hf0, hdiff⟩ :=
      solve_both_mono f (fun t => -g₁ t) (fun t => -g₂ t) x₁ x₂ y₁ y₂ hx_le hy_le hf
        hg₁c.neg hg₂c.neg hg₁a.neg hg₂a.neg (by linarith) (by linarith) hprod
    exact ⟨x, hx, y, hy, hf0, by linarith⟩
