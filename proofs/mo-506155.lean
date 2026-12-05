import OMAStatements.S_mo_506155
import Mathlib

/-!
Post-office metric centred at the fixed point `c` of `T`: `ρ u v = 0` if `u = v`, else
`d(u,c) + d(v,c)`. It dominates the sup metric, is complete (a Cauchy sequence either tends to `c`
or is eventually constant), `T` contracts it, and every point other than `c` is isolated for it,
so its topology is strictly finer than the sup-norm topology.
-/

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_506155.main := by
  intro a b _ hab _ T k _ hk h
  have _ : Nonempty (OMA.S_mo_506155.Paths a b) := ⟨0⟩
  have hT : ContractingWith k T := ⟨hk, LipschitzWith.of_dist_le_mul h⟩
  obtain ⟨c, hc⟩ : ∃ c, T c = c := ⟨ContractingWith.fixedPoint T hT, hT.fixedPoint_isFixedPt⟩
  obtain ⟨d, hd⟩ : ∃ d : OMA.S_mo_506155.Paths a b → OMA.S_mo_506155.Paths a b → ℝ,
      ∀ u v, d u v = dist u v := ⟨fun u v => dist u v, fun _ _ => rfl⟩
  have hdnn : ∀ u v, 0 ≤ d u v := fun u v => by rw [hd]; exact dist_nonneg
  have hdself : ∀ u, d u u = 0 := fun u => by rw [hd]; exact dist_self u
  have hopenD : ∀ s : Set (OMA.S_mo_506155.Paths a b), IsOpen s →
      ∀ x ∈ s, ∃ ε > 0, ∀ z, d z x < ε → z ∈ s := by
    intro s hs x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs x hx
    exact ⟨ε, hε, fun z hz => hball (by rw [Metric.mem_ball, ← hd]; exact hz)⟩
  have hpert : ∀ w : OMA.S_mo_506155.Paths a b, ∀ ε > 0, ∃ v, v ≠ w ∧ d v w < ε := by
    intro w ε hε
    refine ⟨w + ContinuousMap.const (Set.Icc a b) (ε / 2), fun h4 => ?_, ?_⟩
    · have h5 := DFunLike.congr_fun h4 ⟨a, Set.left_mem_Icc.mpr hab⟩
      change w _ + ε / 2 = w _ at h5
      linarith
    · rw [hd]
      refine (ContinuousMap.dist_lt_iff hε).mpr fun t => ?_
      show dist (w t + ε / 2) (w t) < ε
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
  obtain ⟨w, hw⟩ : ∃ w : OMA.S_mo_506155.Paths a b, w ≠ c := by
    obtain ⟨v, hv, -⟩ := hpert c 1 one_pos
    exact ⟨v, hv⟩
  have hwc : 0 < d w c := by rw [hd]; exact dist_pos.mpr hw
  have hcontrD : ∀ u v, d (T u) (T v) ≤ k * d u v := fun u v => by
    rw [hd, hd]; exact h u v
  obtain ⟨ρ, hρ⟩ : ∃ ρ : OMA.S_mo_506155.Paths a b → OMA.S_mo_506155.Paths a b → ℝ,
      ∀ u v, ρ u v = if u = v then 0 else d u c + d v c :=
    ⟨fun u v => if u = v then 0 else d u c + d v c, fun _ _ => rfl⟩
  have hρ0 : ∀ u, ρ u u = 0 := fun u => by rw [hρ, if_pos rfl]
  have hρne : ∀ u v, u ≠ v → ρ u v = d u c + d v c := fun u v huv => by
    rw [hρ, if_neg huv]
  have hρnn : ∀ u v, 0 ≤ ρ u v := by
    intro u v
    by_cases huv : u = v
    · rw [huv, hρ0]
    · rw [hρne _ _ huv]; linarith [hdnn u c, hdnn v c]
  have hρcomm : ∀ u v, ρ u v = ρ v u := by
    intro u v
    by_cases huv : u = v
    · rw [huv]
    · rw [hρne _ _ huv, hρne _ _ (Ne.symm huv), add_comm]
  have hρtri : ∀ u v w, ρ u w ≤ ρ u v + ρ v w := by
    intro u v w
    by_cases huw : u = w
    · rw [huw]; linarith [hρ0 w, hρnn w v, hρnn v w]
    by_cases huv : u = v
    · rw [huv]; linarith [hρ0 v]
    by_cases hvw : v = w
    · rw [hvw]; linarith [hρ0 w]
    rw [hρne _ _ huw, hρne _ _ huv, hρne _ _ hvw]
    linarith [hdnn v c]
  have hρeq : ∀ u v, ρ u v = 0 → u = v := by
    intro u v h0
    by_contra huv
    rw [hρne _ _ huv] at h0
    have hu := hdnn u c
    have hv := hdnn v c
    have h1 : d u c = 0 := by linarith
    have h2 : d v c = 0 := by linarith
    rw [hd, dist_eq_zero] at h1 h2
    exact huv (h1.trans h2.symm)
  have hle : ∀ u v, d u v ≤ ρ u v := by
    intro u v
    by_cases huv : u = v
    · rw [huv, hdself, hρ0]
    · rw [hρne _ _ huv, hd, hd, hd]; exact dist_triangle_right u v c
  let m : MetricSpace (OMA.S_mo_506155.Paths a b) :=
    { dist := ρ
      dist_self := hρ0
      dist_comm := hρcomm
      dist_triangle := hρtri
      eq_of_dist_eq_zero := fun h0 => hρeq _ _ h0 }
  have hcontr : @ContractingWith _ m.toEMetricSpace k T := by
    refine ⟨hk, @LipschitzWith.of_dist_le_mul _ _ m.toPseudoMetricSpace m.toPseudoMetricSpace
      k T ?_⟩
    intro u v
    show ρ (T u) (T v) ≤ (k : ℝ) * ρ u v
    by_cases huv : u = v
    · rw [huv, hρ0, hρ0, mul_zero]
    by_cases hTuv : T u = T v
    · rw [hTuv, hρ0]; exact mul_nonneg (NNReal.coe_nonneg k) (hρnn u v)
    rw [hρne _ _ hTuv, hρne _ _ huv, mul_add]
    have h1 := hcontrD u c
    have h2 := hcontrD v c
    rw [hc] at h1 h2
    linarith
  have hcomp : @CompleteSpace _ m.toUniformSpace := by
    refine @Metric.complete_of_cauchySeq_tendsto _ m.toPseudoMetricSpace ?_
    intro x hx
    have hx' := (@Metric.cauchySeq_iff _ _ m.toPseudoMetricSpace _ _ x).mp hx
    by_cases hA : ∀ ε > 0, ∃ N, ∀ n ≥ N, d (x n) c < ε
    · refine ⟨c, (@Metric.tendsto_atTop _ _ m.toPseudoMetricSpace _ _ x c).mpr ?_⟩
      intro ε hε
      obtain ⟨N, hN⟩ := hA ε hε
      refine ⟨N, fun n hn => ?_⟩
      show ρ (x n) c < ε
      by_cases hxn : x n = c
      · rw [hxn, hρ0]; exact hε
      · rw [hρne _ _ hxn, hdself, add_zero]; exact hN n hn
    · push Not at hA
      obtain ⟨ε0, hε0, hB⟩ := hA
      obtain ⟨N, hN⟩ := hx' ε0 hε0
      obtain ⟨n0, hn0, hd0⟩ := hB N
      have hconst : ∀ i ≥ N, x i = x n0 := by
        intro i hi
        by_contra hne
        have h1 := hN i hi n0 hn0
        change ρ (x i) (x n0) < ε0 at h1
        rw [hρne _ _ hne] at h1
        linarith [hdnn (x i) c]
      refine ⟨x n0, (@Metric.tendsto_atTop _ _ m.toPseudoMetricSpace _ _ x (x n0)).mpr ?_⟩
      intro ε hε
      refine ⟨N, fun n hn => ?_⟩
      show ρ (x n) (x n0) < ε
      rw [hconst n hn, hρ0]
      exact hε
  have hle' : m.toUniformSpace.toTopologicalSpace ≤
      (inferInstance : TopologicalSpace (OMA.S_mo_506155.Paths a b)) := by
    rw [TopologicalSpace.le_def]
    intro s hs
    refine (@Metric.isOpen_iff _ m.toPseudoMetricSpace s).mpr fun y hy => ?_
    obtain ⟨ε, hε, hball⟩ := hopenD s hs y hy
    exact ⟨ε, hε, fun z hz => hball z (lt_of_le_of_lt (hle z y) hz)⟩
  refine ⟨m, hcomp, lt_of_le_of_ne hle' ?_, hcontr⟩
  intro heq
  have hopen : @IsOpen _ m.toUniformSpace.toTopologicalSpace {w} := by
    refine (@Metric.isOpen_iff _ m.toPseudoMetricSpace {w}).mpr ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    refine ⟨d w c, hwc, fun v hv => ?_⟩
    change ρ v w < d w c at hv
    rw [Set.mem_singleton_iff]
    by_contra hvw
    rw [hρne _ _ hvw] at hv
    linarith [hdnn v c]
  rw [heq] at hopen
  obtain ⟨ε, hε, hball⟩ := hopenD {w} hopen w (Set.mem_singleton w)
  obtain ⟨v, hvw, hv⟩ := hpert w ε hε
  exact hvw (Set.mem_singleton_iff.mp (hball v hv))
