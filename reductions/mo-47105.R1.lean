import OMAStatements.S_mo_47105

namespace OMA.R_mo_47105_R1

open Filter Metric Set
open scoped Topology

/-- Nonexpansive maps on a bounded convex set have approximate fixed points. -/
def H1 : Prop :=
  let E := lp (fun _ : ℕ => ℝ) 2
  ∀ (C : Set E) (T : E → Set E), C.Nonempty → Bornology.IsBounded C → Convex ℝ C →
    (∀ x ∈ C, (T x).Nonempty ∧ T x ⊆ C) →
    (∀ x ∈ C, ∀ y ∈ C, hausdorffEDist (T x) (T y) ≤ edist x y) →
    ∀ ε > (0 : ℝ), ∃ x ∈ C, ∃ y ∈ T x, dist x y < ε

/-- The remaining problem is to obtain a norm-convergent choice of approximate pairs
on a noncompact bounded closed convex set. -/
def H2 : Prop :=
  let E := lp (fun _ : ℕ => ℝ) 2
  ∀ (C : Set E) (T : E → Set E), C.Nonempty → Bornology.IsBounded C →
    IsClosed C → Convex ℝ C → ¬ IsCompact C →
    (∀ x ∈ C, (T x).Nonempty ∧ IsClosed (T x) ∧ T x ⊆ C) →
    (∀ x ∈ C, ∀ y ∈ C, hausdorffEDist (T x) (T y) ≤ edist x y) →
    (∀ ε > (0 : ℝ), ∃ x ∈ C, ∃ y ∈ T x, dist x y < ε) →
    ∃ (x : E) (u v : ℕ → E), (∀ n, u n ∈ C ∧ v n ∈ T (u n)) ∧
      Tendsto u atTop (𝓝 x) ∧ Tendsto v atTop (𝓝 x)

theorem fixed_of_pair_limit {E : Type*} [MetricSpace E] {C : Set E} {T : E → Set E}
    (hC : IsClosed C) (hclosed : ∀ x ∈ C, IsClosed (T x))
    (hT : ∀ x ∈ C, ∀ y ∈ C, hausdorffEDist (T x) (T y) ≤ edist x y)
    {x : E} {u v : ℕ → E} (hp : ∀ n, u n ∈ C ∧ v n ∈ T (u n))
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 x)) : x ∈ C ∧ x ∈ T x := by
  have hx : x ∈ C := hC.mem_of_tendsto hu (Eventually.of_forall fun n => (hp n).1)
  refine ⟨hx, (mem_iff_infEDist_zero_of_closed (hclosed x hx)).2 ?_⟩
  have hlim : Tendsto (fun n => edist x (v n) + edist (u n) x) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
    simpa only [edist_self, zero_add] using (hc.edist hv).add (hu.edist hc)
  apply nonpos_iff_eq_zero.mp
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n => ?_
  calc
    infEDist x (T x) ≤ edist x (v n) + infEDist (v n) (T x) := infEDist_le_edist_add_infEDist
    _ ≤ edist x (v n) + hausdorffEDist (T (u n)) (T x) :=
      add_le_add (le_refl _) (infEDist_le_hausdorffEDist_of_mem (hp n).2)
    _ ≤ _ := add_le_add (le_refl _) (hT (u n) (hp n).1 x hx)

theorem compact_pairs {E : Type*} [MetricSpace E] {C : Set E} {T : E → Set E}
    (hC : IsCompact C)
    (happrox : ∀ ε > (0 : ℝ), ∃ x ∈ C, ∃ y ∈ T x, dist x y < ε) :
    ∃ (x : E) (u v : ℕ → E), (∀ n, u n ∈ C ∧ v n ∈ T (u n)) ∧
      Tendsto u atTop (𝓝 x) ∧ Tendsto v atTop (𝓝 x) := by
  choose u hu v hv hd using fun n : ℕ => happrox (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨x, _, φ, hφ, hlim⟩ := hC.tendsto_subseq hu
  refine ⟨x, u ∘ φ, v ∘ φ, fun n => ⟨hu _, hv _⟩, hlim, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have herror : Tendsto (fun n : ℕ => dist (v (φ n)) (u (φ n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    rw [dist_comm]
    exact (hd _).le
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (u (φ n)) _) ?_
  simpa only [zero_add, Function.comp_apply] using
    herror.add (tendsto_iff_dist_tendsto_zero.mp hlim)

theorem main : H1 → H2 → type_of% @OMA.S_mo_47105.main := by
  intro approx limit C T hne hb hclosed hconv hvalues hT
  have ha := approx C T hne hb hconv (fun y hy => ⟨(hvalues y hy).1, (hvalues y hy).2.2⟩) hT
  by_cases hc : IsCompact C
  · obtain ⟨x, u, v, hp, hu, hv⟩ := compact_pairs hc ha
    exact ⟨x, fixed_of_pair_limit hclosed (fun y hy => (hvalues y hy).2.1) hT hp hu hv⟩
  · obtain ⟨x, u, v, hp, hu, hv⟩ := limit C T hne hb hclosed hconv hc hvalues hT ha
    exact ⟨x, fixed_of_pair_limit hclosed (fun y hy => (hvalues y hy).2.1) hT hp hu hv⟩

end OMA.R_mo_47105_R1
