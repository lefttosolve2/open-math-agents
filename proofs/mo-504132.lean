import OMAStatements.S_mo_504132
import Mathlib

/-!
Part 1: closures do not change `infEDist`. Upper bound: a point `s ∈ S` with `f s` close to `y`
has points of `A i` eventually close to it, whose images are close to `f s` by continuity.
Lower bound: for `b` below the limit, the compact set `K = f⁻¹(closedEBall y b)` misses the
closed set `S`, so each point of `K` has a ball eventually missing `A i`; compactness gives
that eventually `A i` misses `K`, so all of `f '' A i` is at distance `≥ b` from `y`.
Part 2: `f = 0`, `A n = {n}`, `S = ∅`: `A n` tends to `∅`, but `f '' A n = {0}`.
-/

open Set Filter Metric in
open scoped Topology ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_504132.main := by
  refine ⟨?_, ?_⟩
  · intro X Y ι _ _ l A S f hS hf hprop hW y
    simp only [infEDist_closure]
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨b, hab, hb⟩ := exists_between ha
      have hbtop : b ≠ ∞ := (lt_of_lt_of_le hb le_top).ne
      have hK := hprop y b hbtop
      have hKS : ∀ x ∈ f ⁻¹' closedEBall y b, x ∉ S := by
        intro x hx hxS
        have h1 : infEDist y (f '' S) ≤ edist y (f x) :=
          infEDist_le_edist_of_mem (mem_image_of_mem f hxS)
        have h2 : edist (f x) y ≤ b := hx
        rw [edist_comm] at h2
        exact absurd hb (not_lt.2 (h1.trans h2))
      have hev : ∀ᶠ i in l, ∀ x ∈ f ⁻¹' closedEBall y b, x ∉ A i := by
        refine IsCompact.induction_on hK (p := fun s => ∀ᶠ i in l, ∀ x ∈ s, x ∉ A i)
          ?_ ?_ ?_ ?_
        · exact Eventually.of_forall fun _ x hx => absurd hx (notMem_empty x)
        · intro s t hst (ht : ∀ᶠ i in l, ∀ x ∈ t, x ∉ A i)
          exact ht.mono fun i hi x hx => hi x (hst hx)
        · intro s t (hs : ∀ᶠ i in l, ∀ x ∈ s, x ∉ A i) (ht : ∀ᶠ i in l, ∀ x ∈ t, x ∉ A i)
          show ∀ᶠ i in l, ∀ x ∈ s ∪ t, x ∉ A i
          filter_upwards [hs, ht] with i hi hi' x hx
          rcases hx with hx | hx
          · exact hi x hx
          · exact hi' x hx
        · intro k hk
          have hpos : 0 < infEDist k S := by
            rw [infEDist_pos_iff_notMem_closure, hS.closure_eq]
            exact hKS k hk
          obtain ⟨c, hc0, hc⟩ := exists_between hpos
          refine ⟨eball k c, mem_nhdsWithin_of_mem_nhds (eball_mem_nhds k hc0), ?_⟩
          show ∀ᶠ i in l, ∀ x ∈ eball k c, x ∉ A i
          filter_upwards [(tendsto_order.1 (hW k)).1 c hc] with i hi x hx hxA
          have h3 : infEDist k (A i) ≤ edist k x := infEDist_le_edist_of_mem hxA
          rw [mem_eball'] at hx
          exact lt_irrefl _ ((hi.trans_le h3).trans hx)
      filter_upwards [hev] with i hi
      refine lt_of_lt_of_le hab ?_
      rw [le_infEDist]
      rintro _ ⟨x, hx, rfl⟩
      have h4 : x ∉ f ⁻¹' closedEBall y b := fun h => hi x h hx
      simp only [mem_preimage, mem_closedEBall, not_le] at h4
      rw [edist_comm] at h4
      exact h4.le
    · obtain ⟨_, ⟨s, hs, rfl⟩, hsa⟩ := infEDist_lt_iff.1 ha
      have hU : f ⁻¹' eball y a ∈ 𝓝 s :=
        hf.continuousAt.preimage_mem_nhds (isOpen_eball.mem_nhds (mem_eball'.2 hsa))
      obtain ⟨η, hη, hsub⟩ := EMetric.mem_nhds_iff.1 hU
      have h0 : infEDist s S = 0 := infEDist_zero_of_mem hs
      have hev := (tendsto_order.1 (hW s)).2 η (by rw [h0]; exact hη)
      filter_upwards [hev] with i hi
      obtain ⟨x, hx, hxs⟩ := infEDist_lt_iff.1 hi
      have hxU : f x ∈ eball y a := hsub (mem_eball'.2 hxs)
      exact lt_of_le_of_lt (infEDist_le_edist_of_mem (mem_image_of_mem f hx)) (mem_eball'.1 hxU)
  · refine ⟨fun _ => 0, fun n => {(n : ℝ)}, ∅, continuous_const, fun n => isClosed_singleton,
      isClosed_empty, ?_, ?_⟩
    · intro x
      rw [infEDist_empty]
      simp only [infEDist_singleton]
      refine ENNReal.tendsto_nhds_top fun k => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (x + k)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      have h : (k : ℝ) < dist x n := by
        rw [Real.dist_eq]
        calc (k : ℝ) < n - x := by linarith
          _ ≤ |x - n| := by rw [abs_sub_comm]; exact le_abs_self _
      rw [edist_dist, ← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (Nat.cast_nonneg k) h)).2 h
    · intro h
      have h0 := h 0
      simp only [image_empty, closure_empty, infEDist_empty, image_singleton, closure_singleton,
        infEDist_singleton, edist_self] at h0
      exact absurd (tendsto_nhds_unique tendsto_const_nhds h0) ENNReal.zero_ne_top
