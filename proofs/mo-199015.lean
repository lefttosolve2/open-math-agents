import OMAStatements.S_mo_199015
import Mathlib

/-!
# mo-199015: the weak topology on a pre-Hilbert space via inner products

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/199015

Proof. `InnerCauchy` is the usual Cauchy condition, since `‖d‖ = √(re ⟪d, d⟫)`. A Cauchy
sequence `u` in `E` converges in the completion `Ê` to some `ŷ`, and by continuity of the inner
product `lim ⟪u n, x⟫ = ⟪ŷ, x⟫`, so `innerLimit u` is the continuous functional `⟪ŷ, ·⟫`
restricted to `E`. Conversely a continuous functional `f` on `E` extends to `Ê`, where the
Fréchet–Riesz theorem gives `f = ⟪ŷ, ·⟫`; density of `E` in `Ê` gives a sequence `u` in `E`
converging to `ŷ`, which is Cauchy and has `innerLimit u = f`. So the two families of maps
coincide, and so do the initial topologies.
-/

open Filter TopologicalSpace Topology UniformSpace
open scoped InnerProductSpace

namespace OMA.P199015

open OMA.S_mo_199015

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

lemma innerCauchy_iff (u : ℕ → E) : InnerCauchy 𝕜 u ↔ CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  unfold InnerCauchy
  simp only [dist_eq_norm, norm_eq_sqrt_re_inner (𝕜 := 𝕜)]

lemma innerLimit_eq (u : ℕ → E) (y : Completion E)
    (hy : Tendsto (fun n => (u n : Completion E)) atTop (𝓝 y)) (x : E) :
    innerLimit 𝕜 u x = ⟪y, (x : Completion E)⟫_𝕜 := by
  unfold innerLimit
  apply Tendsto.limUnder_eq
  have h : Tendsto (fun n => ⟪(u n : Completion E), (x : Completion E)⟫_𝕜) atTop
      (𝓝 ⟪y, (x : Completion E)⟫_𝕜) := hy.inner tendsto_const_nhds
  simpa only [Completion.inner_coe] using h

lemma weak_eq : (inferInstance : TopologicalSpace (WeakSpace 𝕜 E)) =
    ⨅ f : E →L[𝕜] 𝕜, induced (fun x : E => f x) inferInstance := by
  change induced (fun (x : E) (f : E →L[𝕜] 𝕜) => f x) Pi.topologicalSpace = _
  rw [Pi.topologicalSpace, induced_iInf]
  simp only [induced_compose]
  rfl

lemma exists_dual (u : ℕ → E) (hu : InnerCauchy 𝕜 u) :
    ∃ f : E →L[𝕜] 𝕜, innerLimit 𝕜 u = fun x => f x := by
  have hc : CauchySeq (fun n => (u n : Completion E)) :=
    (Completion.uniformContinuous_coe E).comp_cauchySeq ((innerCauchy_iff u).1 hu)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨(innerSL 𝕜 y).comp (Completion.toComplL (𝕜 := 𝕜) (E := E)), ?_⟩
  funext x
  rw [innerLimit_eq u y hy x]
  rfl

lemma exists_seq (f : E →L[𝕜] 𝕜) :
    ∃ u : ℕ → E, InnerCauchy 𝕜 u ∧ innerLimit 𝕜 u = fun x => f x := by
  have hd : DenseRange (Completion.toComplL (𝕜 := 𝕜) (E := E)) := Completion.denseRange_coe
  have hi : IsUniformInducing (Completion.toComplL (𝕜 := 𝕜) (E := E)) :=
    Completion.isUniformInducing_coe E
  set g : Completion E →L[𝕜] 𝕜 := f.extend (Completion.toComplL (𝕜 := 𝕜) (E := E)) with hg
  have hgx : ∀ x : E, g (x : Completion E) = f x := fun x => f.extend_eq hd hi x
  set y : Completion E := (InnerProductSpace.toDual 𝕜 (Completion E)).symm g with hy
  have hyx : ∀ z : Completion E, ⟪y, z⟫_𝕜 = g z := fun z => by
    rw [hy, InnerProductSpace.toDual_symm_apply]
  have hmem : y ∈ closure (Set.range ((↑) : E → Completion E)) :=
    (Completion.denseRange_coe (α := E)) y
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  choose u hu using hv
  have hlim' : Tendsto (fun n => (u n : Completion E)) atTop (𝓝 y) := by
    simpa only [hu] using hlim
  refine ⟨u, ?_, ?_⟩
  · rw [innerCauchy_iff]
    have hc := hlim'.cauchySeq
    rw [Metric.cauchySeq_iff] at hc ⊢
    simpa only [Completion.dist_eq] using hc
  · funext x
    rw [innerLimit_eq u y hlim' x, hyx, hgx]

end OMA.P199015

theorem OMA.solution : type_of% @OMA.S_mo_199015.main := by
  intro 𝕜 E _ _ _
  rw [OMA.P199015.weak_eq]
  apply le_antisymm
  · refine le_iInf fun u => ?_
    obtain ⟨f, hf⟩ := OMA.P199015.exists_dual u.1 u.2
    rw [hf]
    exact iInf_le _ f
  · refine le_iInf fun f => ?_
    obtain ⟨u, hu, hf⟩ := OMA.P199015.exists_seq f
    rw [← hf]
    exact iInf_le (fun u : {u : ℕ → E // OMA.S_mo_199015.InnerCauchy 𝕜 u} =>
      induced (OMA.S_mo_199015.innerLimit 𝕜 u.val) inferInstance) ⟨u, hu⟩
