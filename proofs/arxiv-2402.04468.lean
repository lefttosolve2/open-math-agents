import OMAStatements.S_arxiv_2402_04468
import Mathlib

/-!
Delta maps ker Q into ker Q and boundaries into boundaries (Delta (Q u) = Q (-(Delta u))), so it
induces D on the quotient. Delta (Delta v) = Q (H v) + H (Q v) = Q (H v) for a cocycle v, hence D D = 0.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_04468.main := by
  intro k V _ _ _ Q Δ H _ hQΔ hΔΔ
  have hmap : ∀ v ∈ LinearMap.ker Q, Δ v ∈ LinearMap.ker Q := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have h := hQΔ v
    rw [hv, map_zero, add_zero] at h
    exact h
  let Δ' : Module.End k (LinearMap.ker Q) := Δ.restrict hmap
  have hle : OMA.S_arxiv_2402_04468.boundaries Q ≤
      (OMA.S_arxiv_2402_04468.boundaries Q).comap Δ' := by
    intro x hx
    change (x : V) ∈ LinearMap.range Q at hx
    obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hx
    change Δ (x : V) ∈ LinearMap.range Q
    exact ⟨-(Δ u), by rw [map_neg, ← hu, eq_neg_of_add_eq_zero_left (hQΔ u), neg_neg]⟩
  refine ⟨Submodule.mapQ _ _ Δ' hle, ?_, ?_⟩
  · intro v w h
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
    congr 1
    exact Subtype.ext h
  · refine LinearMap.ext fun q => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.comp_apply, Submodule.mapQ_apply, Submodule.mapQ_apply, LinearMap.zero_apply,
      Submodule.Quotient.mk_eq_zero]
    change Δ (Δ (x : V)) ∈ LinearMap.range Q
    rw [hΔΔ, LinearMap.mem_ker.mp x.2, map_zero, add_zero]
    exact LinearMap.mem_range_self Q _
