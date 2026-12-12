import OMAStatements.S_mo_239470

-- Reduction mo-239470.R1 of Uniform approximation of a continuous flow by a $\mathcal{C}^1$ flow
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open scoped Manifold ContDiff Topology
open OpenPartialHomeomorph

namespace OMA.R_mo_239470_R1

universe u

/-- Approximate a continuous flow by the trajectories of a locally Lipschitz vector field.
The Lipschitz condition is imposed in smooth charts and is independent of the choice of
compatible metric on the manifold used to measure the approximation. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ (Θ : Flow ℝ M) (v : (x : M) → TangentSpace (𝓡 n) x),
      (∀ x₀ : M, ∃ K, ∃ s ∈ 𝓝 (extChartAt (𝓡 n) x₀ x₀),
        LipschitzOnWith K (fun z : EuclideanSpace ℝ (Fin n) =>
          let x := (extChartAt (𝓡 n) x₀).symm z
          tangentCoordChange (𝓡 n) x x₀ x (v x)) s) ∧
      (∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Θ t x) v) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Θ t x) < ε

/-- Smooth the generators of locally Lipschitz flows and control their trajectories on
a compact time interval. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Θ : Flow ℝ M) (v : (x : M) → TangentSpace (𝓡 n) x),
    (∀ x₀ : M, ∃ K, ∃ s ∈ 𝓝 (extChartAt (𝓡 n) x₀ x₀),
      LipschitzOnWith K (fun z : EuclideanSpace ℝ (Fin n) =>
        let x := (extChartAt (𝓡 n) x₀).symm z
        tangentCoordChange (𝓡 n) x x₀ x (v x)) s) →
    (∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Θ t x) v) →
    ∀ ε : ℝ, 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Θ t x) (Ψ t x) < ε

/- The atlas transfer follows the smooth three-dimensional Poincaré reduction
   in reductions/PoincareConjecture.poincare_conjecture.variants.smooth_for_three.R1.lean. -/
theorem approximateOnCompactManifold : H1 → H2 →
    type_of% @OMA.S_mo_239470.main.{u} := by
  intro h₁ h₂ n M _ _ _ _ Φ ε hε
  classical
  obtain ⟨f, hf⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := M)
  let _ : Small.{0} M := small_of_injective hf.injective
  let N := Shrink.{0} M
  let q : N ≃ M := (equivShrink M).symm
  let _ : MetricSpace N := MetricSpace.induced q q.injective inferInstance
  let e : N ≃ₜ M := (show N ≃ᵢ M from ⟨q, fun _ _ => rfl⟩).toHomeomorph
  let _ : CompactSpace N := e.symm.compactSpace
  let E := EuclideanSpace ℝ (Fin n)
  let _ : ChartedSpace E N :=
    { atlas := e.transOpenPartialHomeomorph '' atlas E M
      chartAt x := e.transOpenPartialHomeomorph (chartAt E (e x))
      mem_chart_source x := mem_chart_source E (e x)
      chart_mem_atlas x := ⟨_, chart_mem_atlas E (e x), rfl⟩ }
  have : IsManifold (𝓡 n) ∞ N := by
    refine { compatible := ?_ }
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    simp only [Homeomorph.transOpenPartialHomeomorph_eq_trans, trans_symm_eq_symm_trans_symm,
      trans_assoc, ← Homeomorph.symm_toOpenPartialHomeomorph]
    rw [← trans_assoc e.symm.toOpenPartialHomeomorph e.toOpenPartialHomeomorph b,
      ← Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.symm_trans_self,
      Homeomorph.refl_toOpenPartialHomeomorph, refl_trans]
    exact (contDiffGroupoid ∞ (𝓡 n)).compatible ha hb
  have hdown : ContMDiff (𝓡 n) (𝓡 n) 1 e := by
    intro x
    let a := chartAt E (e x)
    let b := chartAt E x
    have hb : b = e.transOpenPartialHomeomorph a := rfl
    have hcomp : ContMDiffOn (𝓡 n) (𝓡 n) 1 (a.symm ∘ b) b.source := by
      apply contMDiffOn_chart_symm.comp contMDiffOn_chart
      change Set.MapsTo b b.source a.target
      rw [hb]
      exact (e.transOpenPartialHomeomorph a).mapsTo
    apply (hcomp.congr ?_).contMDiffAt (b.open_source.mem_nhds (mem_chart_source E x))
    intro y hy
    rw [hb]
    exact (a.left_inv hy).symm
  have hup : ContMDiff (𝓡 n) (𝓡 n) 1 e.symm := by
    intro x
    let a := chartAt E x
    let b := chartAt E (e.symm x)
    have hb : b = e.transOpenPartialHomeomorph a := by
      change e.transOpenPartialHomeomorph (chartAt E (e (e.symm x))) = _
      rw [e.apply_symm_apply]
    have hcomp : ContMDiffOn (𝓡 n) (𝓡 n) 1 (b.symm ∘ a) a.source := by
      apply contMDiffOn_chart_symm.comp contMDiffOn_chart
      change Set.MapsTo a a.source b.target
      rw [hb]
      exact a.mapsTo
    apply (hcomp.congr ?_).contMDiffAt (a.open_source.mem_nhds (mem_chart_source E x))
    intro y hy
    rw [hb]
    change e.symm y = e.symm (a.symm (a y))
    rw [a.left_inv hy]
  let Φ₀ : Flow ℝ N :=
    { toFun := fun t x => e.symm (Φ t (e x))
      cont' := e.symm.continuous.comp (Φ.continuous continuous_fst
        (e.continuous.comp continuous_snd))
      map_add' := fun t s x => by simp only [Φ.map_add, e.apply_symm_apply]
      map_zero' := fun x => by simp only [Φ.map_zero_apply, e.symm_apply_apply] }
  have hε' : 0 < ε / 2 := half_pos hε
  obtain ⟨Θ, v, hv, hcurve, hΦΘ⟩ := h₁ n N Φ₀ (ε / 2) hε'
  obtain ⟨Ψ₀, hΨ₀, hΘΨ⟩ := h₂ n N Θ v hv hcurve (ε / 2) hε'
  let Ψ : Flow ℝ M :=
    { toFun := fun t x => e (Ψ₀ t (e.symm x))
      cont' := e.continuous.comp (Ψ₀.continuous continuous_fst
        (e.symm.continuous.comp continuous_snd))
      map_add' := fun t s x => by simp only [Ψ₀.map_add, e.symm_apply_apply]
      map_zero' := fun x => by simp only [Ψ₀.map_zero_apply, e.apply_symm_apply] }
  refine ⟨Ψ, hdown.comp (hΨ₀.comp (contMDiff_fst.prodMk (hup.comp contMDiff_snd))), ?_⟩
  intro t ht x
  let y := e.symm x
  have he : e (Φ₀ t y) = Φ t x := by
    change e (e.symm (Φ t (e (e.symm x)))) = Φ t x
    simp only [e.apply_symm_apply]
  change dist (Φ t x) (e (Ψ₀ t y)) < ε
  rw [← he]
  change dist (Φ₀ t y) (Ψ₀ t y) < ε
  calc
    _ ≤ dist (Φ₀ t y) (Θ t y) + dist (Θ t y) (Ψ₀ t y) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hΦΘ t ht y) (hΘΨ t ht y)
    _ = ε := add_halves ε

theorem main : H1 → H2 → type_of% @OMA.S_mo_239470.main := by
  exact approximateOnCompactManifold

end OMA.R_mo_239470_R1
