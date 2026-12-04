import OMAStatements.S_arxiv_2402_15311

-- Problem: Scaling Limit of the Kuramoto Model on Random Geometric Graphs
-- Upstream: formal-conjectures statements/arxiv-2402.15311.lean:0 (declaration OMA.S_arxiv_2402_15311.main)
-- Credit: @dsh-kur (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- The upstream target is the paper's discrete comparison principle (Lemma 3.2), not the open
-- conjecture stated in the abstract: for a finite node set with nonnegative weights, the strict
-- differential inequality for the graph Laplacian plus the initial ordering forces the ordering
-- for all times.  Proof: a maximum principle for the proxy M = max_i (v - u), made strict by
-- the strict inequality at an active index; a perturbation of M by a linear function rules out
-- a first crossing.

open Filter
open scoped Topology

lemma oma_Ici_mem_nhds_of_pos {x : ℝ} (hx : 0 < x) : Set.Ici (0:ℝ) ∈ 𝓝 x := by
  rw [Metric.mem_nhds_iff]
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy
  rw [Set.mem_Ici]
  have h := (abs_lt.mp hy).1
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main := by

  classical
  intro V hV N a u v du dv ha hu hv hineq h0 t0 ht0 i0
  haveI hVfin : Finite V := hV
  letI hVft : Fintype V := Fintype.ofFinite V
  haveI : Nonempty V := ⟨i0⟩
  by_contra hbad
  push_neg at hbad
  let w : ℝ → V → ℝ := fun s i => v s i - u s i
  have hwderiv : ∀ s, 0 ≤ s → ∀ i : V,
      HasDerivWithinAt (fun r : ℝ => w r i) (dv s i - du s i) (Set.Ici 0) s := by
    intro s hs i
    exact (hv s hs i).sub (hu s hs i)
  have hwcont : ∀ s, 0 ≤ s → ∀ i : V,
      ContinuousWithinAt (fun r : ℝ => w r i) (Set.Ici 0) s := by
    intro s hs i
    exact (hwderiv s hs i).continuousWithinAt
  let M : ℝ → ℝ := fun s => Finset.univ.sup' Finset.univ_nonempty (fun i => w s i)
  have hMle : ∀ s i, w s i ≤ M s := by
    intro s i
    show w s i ≤ Finset.univ.sup' Finset.univ_nonempty (fun j => w s j)
    rw [Finset.le_sup'_iff]
    exact ⟨i, Finset.mem_univ i, le_rfl⟩
  have hM0 : M 0 ≤ 0 := by
    show Finset.univ.sup' Finset.univ_nonempty (fun i => w 0 i) ≤ 0
    refine Finset.sup'_le Finset.univ_nonempty (fun i => w 0 i) (fun i _ => ?_)
    have h := h0 i
    dsimp only [w]
    linarith
  have hMcont : ∀ s, 0 ≤ s → ContinuousWithinAt M (Set.Ici 0) s := by
    intro s hs
    have h := ContinuousWithinAt.finset_sup'_apply (s := (Finset.univ : Finset V))
      (f := fun i => fun r : ℝ => w r i) Finset.univ_nonempty (fun i _ => hwcont s hs i)
    simpa [M] using h
  have hkey : ∀ s, 0 < s → 0 < M s → ∃ δ > 0, ∀ h, 0 < h → h < δ → M (s + h) < M s := by
    intro s hs hMs
    have hmem : Set.Ici (0:ℝ) ∈ 𝓝 s := oma_Ici_mem_nhds_of_pos hs
    have hstep : ∀ i : V, ∃ δ > 0, ∀ h, 0 < h → h < δ → w (s + h) i < M s := by
      intro i
      by_cases hi : w s i = M s
      · have hsum : (∑ j ∈ N i, a s i j * (w s j - w s i)) ≤ 0 := by
          refine Finset.sum_nonpos ?_
          intro j hj
          have h1 : w s j - w s i ≤ 0 := by
            have := hMle s j
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos (ha s hs.le i j hj) h1
        have hineq' : dv s i - du s i < ∑ j ∈ N i, a s i j * (w s j - w s i) := by
          have h := hineq s hs.le i
          have hsplit : (∑ j ∈ N i, a s i j * (w s j - w s i))
              = (∑ j ∈ N i, a s i j * (v s j - v s i))
                - (∑ j ∈ N i, a s i j * (u s j - u s i)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl ?_
            intro j hj
            dsimp only [w]
            ring
          rw [hsplit]
          linarith
        have hneg : dv s i - du s i < 0 := by linarith
        have hdAt : HasDerivAt (fun r : ℝ => w r i) (dv s i - du s i) s :=
          (hwderiv s hs.le i).hasDerivAt hmem
        have hslope : Tendsto (fun h : ℝ => h⁻¹ * (w (s + h) i - w s i))
            (𝓝[>] (0:ℝ)) (𝓝 (dv s i - du s i)) := by
          simpa [smul_eq_mul] using hdAt.tendsto_slope_zero_right
        have hev : ∀ᶠ h in 𝓝[>] (0:ℝ), h⁻¹ * (w (s + h) i - w s i) < 0 :=
          hslope.eventually_lt_const hneg
        have hev2 : ∀ᶠ h : ℝ in 𝓝 (0:ℝ), h ∈ Set.Ioi (0:ℝ) →
            h⁻¹ * (w (s + h) i - w s i) < 0 := by
          rw [← Filter.eventually_inf_principal]
          exact hev
        obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp hev2
        refine ⟨ε, hε, fun h hh hhε => ?_⟩
        have hdist : dist h 0 < ε := by
          rw [Real.dist_eq, show h - 0 = h by ring, abs_of_pos hh]
          exact hhε
        have h1 : h⁻¹ * (w (s + h) i - w s i) < 0 := hε' hdist hh
        have hil : w (s + h) i < w s i := by
          by_contra hcon
          push_neg at hcon
          have h2 : 0 ≤ h⁻¹ * (w (s + h) i - w s i) :=
            mul_nonneg (le_of_lt (inv_pos.mpr hh)) (by linarith)
          linarith
        linarith [hi]
      · have hlt : w s i < M s := lt_of_le_of_ne (hMle s i) hi
        have hcontAt : ContinuousAt (fun r : ℝ => w r i) s :=
          (hwcont s hs.le i).continuousAt hmem
        have hev : ∀ᶠ r in 𝓝 s, w r i < M s := hcontAt.tendsto.eventually_lt_const hlt
        obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
        refine ⟨δ, hδpos, fun h hh hhδ => ?_⟩
        have hdist : dist (s + h) s < δ := by
          rw [Real.dist_eq, show s + h - s = h by ring, abs_of_pos hh]
          exact hhδ
        exact hδ hdist
    choose δf hδfpos hδf using hstep
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty δf
    have hcpos : 0 < c := by
      show 0 < Finset.univ.inf' Finset.univ_nonempty δf
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hδfpos i
    refine ⟨c, hcpos, fun h hh hhc => ?_⟩
    show Finset.univ.sup' Finset.univ_nonempty (fun i => w (s + h) i) < M s
    rw [Finset.sup'_lt_iff]
    intro i _
    exact hδf i h hh (lt_of_lt_of_le hhc (Finset.inf'_le δf (Finset.mem_univ i)))
  have hbad0 : 0 < w t0 i0 := by
    dsimp only [w]
    linarith
  have hMt0 : 0 < M t0 := lt_of_lt_of_le hbad0 (hMle t0 i0)
  let lam : ℝ := w t0 i0 / (2 * (t0 + 1))
  have hlam : 0 < lam := by
    have h1 : (0:ℝ) < 2 * (t0 + 1) := by linarith
    exact div_pos hbad0 h1
  let g : ℝ → ℝ := fun s => M s - lam * (s + 1)
  have hg0 : g 0 < 0 := by
    have h1 : g 0 = M 0 - lam := by dsimp only [g]; ring
    linarith
  have hgt0 : 0 < g t0 := by
    have hlam_eq : lam * (t0 + 1) = w t0 i0 / 2 := by
      dsimp only [lam]
      have hne : (2 * (t0 + 1) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    have h1 : g t0 = M t0 - lam * (t0 + 1) := rfl
    linarith [hMle t0 i0]
  have hgcont : ∀ s, 0 < s → ContinuousAt g s := by
    intro s hs
    have hMs : ContinuousAt M s :=
      (hMcont s hs.le).continuousAt (oma_Ici_mem_nhds_of_pos hs)
    have h1 : ContinuousAt (fun r : ℝ => M r - lam * (r + 1)) s :=
      hMs.sub (by fun_prop)
    simpa [g] using h1
  let A : Set ℝ := {s : ℝ | s ∈ Set.Icc (0:ℝ) t0 ∧ g s ≤ 0}
  have hA0 : (0:ℝ) ∈ A := ⟨⟨le_rfl, ht0⟩, le_of_lt hg0⟩
  have hAbd : BddAbove A := ⟨t0, fun x hx => hx.1.2⟩
  let t1 : ℝ := sSup A
  have ht1_nonneg : 0 ≤ t1 := le_csSup hAbd hA0
  have ht1_le : t1 ≤ t0 := csSup_le ⟨0, hA0⟩ (fun x hx => hx.1.2)
  have ht0pos : 0 < t0 := by
    rcases lt_or_eq_of_le ht0 with h | h
    · exact h
    · exfalso
      rw [← h] at hMt0
      linarith [hM0]
  have hgcont0 : ContinuousWithinAt g (Set.Ici 0) 0 := by
    have h1 : ContinuousWithinAt (fun r : ℝ => M r - lam * (r + 1)) (Set.Ici 0) 0 :=
      (hMcont 0 le_rfl).sub (by fun_prop)
    simpa [g] using h1
  have hev0 : ∀ᶠ s in 𝓝[Set.Ici 0] (0:ℝ), g s < 0 := hgcont0.eventually_lt_const hg0
  have hev0' : ∀ᶠ s : ℝ in 𝓝 (0:ℝ), s ∈ Set.Ici (0:ℝ) → g s < 0 := by
    rw [← Filter.eventually_inf_principal]
    exact hev0
  obtain ⟨ε0, hε0pos, hε0⟩ := Metric.eventually_nhds_iff.mp hev0'
  have ht1pos : 0 < t1 := by
    have hdpos : 0 < min ε0 t0 / 2 := by
      have h2 : 0 < min ε0 t0 := lt_min hε0pos ht0pos
      linarith
    have hdle : min ε0 t0 / 2 ≤ t0 := by
      have h2 : min ε0 t0 ≤ t0 := min_le_right ε0 t0
      linarith
    have hdmem : min ε0 t0 / 2 ∈ A := by
      refine ⟨⟨le_of_lt hdpos, hdle⟩, ?_⟩
      have hdist : dist (min ε0 t0 / 2) 0 < ε0 := by
        rw [Real.dist_eq, show min ε0 t0 / 2 - 0 = min ε0 t0 / 2 by ring, abs_of_pos hdpos]
        have h2 : min ε0 t0 ≤ ε0 := min_le_left ε0 t0
        linarith
      exact le_of_lt (hε0 hdist (le_of_lt hdpos))
    have hle := le_csSup hAbd hdmem
    linarith
  have hnotMem : ∀ s, t1 < s → s ≤ t0 → 0 < g s := by
    intro s hlt hle
    by_contra hcon
    have hle0 : g s ≤ 0 := le_of_not_gt hcon
    have hmem : s ∈ A := ⟨⟨le_of_lt (lt_of_le_of_lt ht1_nonneg hlt), hle⟩, hle0⟩
    have := le_csSup hAbd hmem
    linarith
  have hgle : g t1 ≤ 0 := by
    by_contra hcon
    have hpos : 0 < g t1 := not_le.mp hcon
    have hcont : ContinuousAt g t1 := hgcont t1 ht1pos
    have hev : ∀ᶠ s in 𝓝 t1, 0 < g s := hcont.eventually_const_lt hpos
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    have hdpos : 0 < min δ t1 / 2 := by
      have h2 : 0 < min δ t1 := lt_min hδpos ht1pos
      linarith
    have hdlt : min δ t1 / 2 < t1 := by
      have h2 : min δ t1 ≤ t1 := min_le_right δ t1
      linarith
    have hdltδ : min δ t1 / 2 < δ := by
      have h2 : min δ t1 ≤ δ := min_le_left δ t1
      linarith
    have hbound : ∀ x ∈ A, x ≤ t1 - min δ t1 / 2 := by
      intro x hx
      by_contra hcon
      have hxlt : t1 - min δ t1 / 2 < x := not_le.mp hcon
      have hxle : x ≤ t1 := le_csSup hAbd hx
      have hdist : dist x t1 < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        linarith
      have hgx := hδ hdist
      linarith [hx.2]
    have hsup := csSup_le ⟨0, hA0⟩ hbound
    linarith
  have hgge : 0 ≤ g t1 := by
    by_contra hcon
    have hneg : g t1 < 0 := not_le.mp hcon
    have ht1lt : t1 < t0 := by
      rcases lt_or_eq_of_le ht1_le with h | h
      · exact h
      · rw [h] at hneg
        linarith [hgt0]
    have hcont : ContinuousAt g t1 := hgcont t1 ht1pos
    have hev : ∀ᶠ s in 𝓝 t1, g s < 0 := hcont.eventually_lt_const hneg
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    have hdpos : 0 < min δ (t0 - t1) / 2 := by
      have h2 : 0 < min δ (t0 - t1) := lt_min hδpos (by linarith)
      linarith
    have hdlt : min δ (t0 - t1) / 2 < t0 - t1 := by
      have h2 : min δ (t0 - t1) ≤ t0 - t1 := min_le_right δ (t0 - t1)
      linarith
    have hdltδ : min δ (t0 - t1) / 2 < δ := by
      have h2 : min δ (t0 - t1) ≤ δ := min_le_left δ (t0 - t1)
      linarith
    have hmemA : t1 + min δ (t0 - t1) / 2 ∈ A := by
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      have hdist : dist (t1 + min δ (t0 - t1) / 2) t1 < δ := by
        rw [Real.dist_eq, show t1 + min δ (t0 - t1) / 2 - t1 = min δ (t0 - t1) / 2 by ring,
          abs_of_pos hdpos]
        exact hdltδ
      exact le_of_lt (hδ hdist)
    have := le_csSup hAbd hmemA
    linarith
  have hg_t1 : g t1 = 0 := le_antisymm hgle hgge
  have ht1lt : t1 < t0 := by
    rcases lt_or_eq_of_le ht1_le with h | h
    · exact h
    · exfalso
      rw [h] at hg_t1
      linarith [hgt0]
  have hMt1pos : 0 < M t1 := by
    have h1 : M t1 = lam * (t1 + 1) := by dsimp only [g] at hg_t1; linarith
    rw [h1]
    have h2 : 0 < t1 + 1 := by linarith
    exact mul_pos hlam h2
  obtain ⟨δ, hδpos, hδ⟩ := hkey t1 ht1pos hMt1pos
  have hdpos : 0 < min δ (t0 - t1) / 2 := by
    have h2 : 0 < min δ (t0 - t1) := lt_min hδpos (by linarith)
    linarith
  have hdltδ : min δ (t0 - t1) / 2 < δ := by
    have h2 : min δ (t0 - t1) ≤ δ := min_le_left δ (t0 - t1)
    linarith
  have hdlt : min δ (t0 - t1) / 2 < t0 - t1 := by
    have h2 : min δ (t0 - t1) ≤ t0 - t1 := min_le_right δ (t0 - t1)
    linarith
  have hgpos : 0 < g (t1 + min δ (t0 - t1) / 2) := hnotMem _ (by linarith) (by linarith)
  have hMs : M t1 < M (t1 + min δ (t0 - t1) / 2) := by
    have hM1 : M t1 = lam * (t1 + 1) := by dsimp only [g] at hg_t1; linarith
    have h2 : M (t1 + min δ (t0 - t1) / 2)
        - lam * ((t1 + min δ (t0 - t1) / 2) + 1)
        = g (t1 + min δ (t0 - t1) / 2) := rfl
    have h3 : lam * (t1 + 1) < lam * ((t1 + min δ (t0 - t1) / 2) + 1) :=
      mul_lt_mul_of_pos_left (by linarith) hlam
    linarith
  have hfin := hδ (min δ (t0 - t1) / 2) hdpos hdltδ
  linarith
