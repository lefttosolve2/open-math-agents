import OMAStatements.S_arxiv_1909_00689

open Filter Set
open scoped Topology

namespace OMA.P_arxiv_1909_00689

open OMA.S_arxiv_1909_00689

variable {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

private theorem noGalerkinProjections (D : CurlTraceGraph V B) :
    ¬ HasGalerkinProjections D := by
  rintro ⟨X, Y, Z, p, q, r, hfinite, happrox, _, hrange, _, _, _, _, _, _, hcomm⟩
  -- The volume projector maps the dense trace kernel into a closed subspace of zero trace.
  have hzero (n : ℕ) (u : D.domain) (hu : u ∈ X n) : D.trace u = 0 := by
    let K : Submodule ℂ D.domain := X n ⊓ LinearMap.ker D.trace
    have : Module.Finite ℂ (X n) := hfinite n
    have : Module.Finite ℂ K :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective inf_le_left)
    let W : Submodule ℂ V := K.map D.domain.subtype
    have hclosed : IsClosed ((p n) ⁻¹' (W : Set V)) :=
      W.closed_of_finiteDimensional.preimage (p n).continuous
    have hsubset : ((↑) '' (LinearMap.ker D.trace : Set D.domain) : Set V) ⊆
        (p n) ⁻¹' (W : Set V) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, _, htrace⟩ := hcomm n x
      have hyX : y ∈ X n := by
        obtain ⟨z, hz, heq⟩ := Submodule.mem_map.mp
          (show (y : V) ∈ (X n).map D.domain.subtype by
            rw [← hrange n]
            exact ⟨(x : V), hy.symm⟩)
        have : z = y := Subtype.ext heq
        rwa [← this]
      exact Submodule.mem_map.mpr ⟨y, ⟨hyX, by simpa [LinearMap.mem_ker.mp hx] using htrace⟩, hy⟩
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (show (u : V) ∈
        LinearMap.range (p n).toLinearMap by
      rw [hrange n]
      exact Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
    have hpx : p n x ∈ W := closure_minimal hsubset hclosed (D.denseZeroTrace x)
    obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp (show (u : V) ∈ W from hx ▸ hpx)
    have : y = u := Subtype.ext heq
    rw [← this]
    exact LinearMap.mem_ker.mp hy.2
  obtain ⟨u, hu⟩ : ∃ u : D.domain, D.trace u ≠ 0 := by
    by_contra! h
    exact D.nonzeroTrace (LinearMap.ext fun x => h x)
  obtain ⟨n, v, hv, hdist⟩ := (happrox u ‖D.trace u‖ (norm_pos_iff.mpr hu)).exists
  rw [hzero n v hv, sub_zero] at hdist
  nlinarith only [hdist, sq_nonneg ‖(u : V) - (v : V)‖, sq_nonneg ‖D.curl u - D.curl v‖]

end OMA.P_arxiv_1909_00689

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00689.main) := by
  rintro ⟨V, B, hV, hVℂ, hB, hBℂ, D, h⟩
  exact OMA.P_arxiv_1909_00689.noGalerkinProjections D h
