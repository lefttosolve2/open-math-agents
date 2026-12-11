import OMAStatements.S_mo_219186
import Mathlib

/-!
Each `u ⟨n, k⟩` vanishes off a cell of length `1 / (n + 1)`, so the measure of the set where it
is large is at most `1 / (n + 1)`, which tends to zero along the levels. On `[0, 1)` exactly one
cell of level `n` contains `x` (the one of index `⌊x (n + 1)⌋₊`), so every level average is `1`
there, which rules out convergence in measure to `0` of any family of level averages.
-/

open MeasureTheory Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_219186.main := by
  have h3 : ∀ n x, x ∈ Ico (0 : ℝ) 1 → OMA.S_mo_219186.averages n x = 1 := by
    intro n x hx
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hx0 : 0 ≤ x * ((n : ℝ) + 1) := mul_nonneg hx.1 hn.le
    have hlt : ⌊x * ((n : ℝ) + 1)⌋₊ < n + 1 := by
      rw [Nat.floor_lt hx0]
      push_cast
      nlinarith [hx.2]
    have hmem : ∀ k : Fin (n + 1),
        x ∈ OMA.S_mo_219186.part n k ↔ ⌊x * ((n : ℝ) + 1)⌋₊ = k.val := by
      intro k
      rw [Nat.floor_eq_iff hx0]
      simp only [OMA.S_mo_219186.part, Set.mem_Ico]
      rw [div_le_iff₀ hn, lt_div_iff₀ hn]
    unfold OMA.S_mo_219186.averages
    rw [Finset.sum_eq_single ⟨_, hlt⟩]
    · simp only [OMA.S_mo_219186.u]
      rw [Set.indicator_of_mem ((hmem _).2 rfl)]
      exact one_div_mul_cancel hn.ne'
    · intro b _ hb
      simp only [OMA.S_mo_219186.u]
      rw [Set.indicator_of_notMem, mul_zero]
      intro h
      exact hb (Fin.ext ((hmem b).1 h).symm)
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨?_, ?_, h3, ?_⟩
  · intro i
    exact measurable_const.indicator measurableSet_Ico
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hlim : Tendsto (fun i : OMA.S_mo_219186.Index => ENNReal.ofReal (1 / ((i.1 : ℝ) + 1)))
        (comap Sigma.fst atTop) (𝓝 0) := by
      have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      rw [ENNReal.ofReal_zero] at this
      exact this.comp tendsto_comap
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      (fun i => ?_)
    obtain ⟨n, k⟩ := i
    have hsub : {x | ε ≤ ‖OMA.S_mo_219186.u ⟨n, k⟩ x - 0‖} ⊆ OMA.S_mo_219186.part n k := by
      intro x hx
      by_contra h
      have h0 : OMA.S_mo_219186.u ⟨n, k⟩ x = 0 := Set.indicator_of_notMem h _
      have hx' : ε ≤ ‖OMA.S_mo_219186.u ⟨n, k⟩ x - 0‖ := hx
      rw [h0, sub_zero, norm_zero] at hx'
      exact absurd hx' (not_le.mpr hε)
    have hvol : volume (OMA.S_mo_219186.part n k) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [OMA.S_mo_219186.part, Real.volume_Ico]
      congr 1
      ring
    exact (Measure.restrict_apply_le _ _).trans ((measure_mono hsub).trans hvol.le)
  · intro J l _ j h
    rw [tendstoInMeasure_iff_norm] at h
    have hev := (tendsto_order.1 (h 1 one_pos)).2 1 one_pos
    obtain ⟨i, hi⟩ := hev.exists
    have hsub : Ico (0 : ℝ) 1 ⊆ {x | (1 : ℝ) ≤ ‖OMA.S_mo_219186.averages (j i) x - 0‖} := by
      intro x hx
      show (1 : ℝ) ≤ ‖OMA.S_mo_219186.averages (j i) x - 0‖
      rw [h3 _ x hx, sub_zero, norm_one]
    have hge : (1 : ENNReal) ≤
        OMA.S_mo_219186.unitMeasure {x | (1 : ℝ) ≤ ‖OMA.S_mo_219186.averages (j i) x - 0‖} := by
      calc (1 : ENNReal) = OMA.S_mo_219186.unitMeasure (Ico 0 1) := by
            rw [OMA.S_mo_219186.unitMeasure, Measure.restrict_apply_self, Real.volume_Ico,
              sub_zero, ENNReal.ofReal_one]
        _ ≤ _ := measure_mono hsub
    exact absurd hi (not_lt.mpr hge)
