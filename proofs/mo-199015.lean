import OMAStatements.S_mo_199015
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend

/-!
Both topologies are initial topologies for a family of scalar maps, and the two families are the
same set of functions. In the completion `Ĉ` of `E` (a Hilbert space), an inner-Cauchy sequence
`u` converges to some `y`, and `x ↦ lim ⟪u n, x⟫ = ⟪y, x⟫` is a continuous linear functional.
Conversely, a continuous functional `f` extends to `Ĉ`, is `⟪y, ·⟫` by the Riesz
representation, and `y` is a limit of a sequence from `E`, which is inner-Cauchy.
-/

namespace OMA.P199015

open OMA.S_mo_199015 Filter TopologicalSpace UniformSpace
open scoped InnerProductSpace Topology

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

theorem innerCauchy_iff (u : ℕ → E) :
    InnerCauchy 𝕜 u ↔ CauchySeq (fun n => (u n : Completion E)) := by
  rw [Metric.cauchySeq_iff']
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Completion.dist_eq, dist_eq_norm, norm_eq_sqrt_re_inner (𝕜 := 𝕜)]
    exact hN n hn N le_rfl
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hN m hm
    have h2 := hN n hn
    rw [Completion.dist_eq] at h1 h2
    rw [← norm_eq_sqrt_re_inner (𝕜 := 𝕜), ← dist_eq_norm]
    calc dist (u m) (u n) ≤ dist (u m) (u N) + dist (u n) (u N) := dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := by ring

theorem limit_eq (u : ℕ → E) (y : Completion E)
    (hy : Tendsto (fun n => (u n : Completion E)) atTop (𝓝 y)) (x : E) :
    innerLimit 𝕜 u x = ⟪y, (x : Completion E)⟫_𝕜 := by
  unfold innerLimit
  apply Tendsto.limUnder_eq
  have := Filter.Tendsto.inner (𝕜 := 𝕜) hy (tendsto_const_nhds (x := (x : Completion E)))
  simpa [Completion.inner_coe] using this

theorem familyA (u : ℕ → E) (hu : InnerCauchy 𝕜 u) :
    ∃ f : StrongDual 𝕜 E, ∀ x, innerLimit 𝕜 u x = f x := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete ((innerCauchy_iff u).1 hu)
  refine ⟨(InnerProductSpace.toDual 𝕜 (Completion E) y).comp Completion.toComplL, fun x => ?_⟩
  rw [limit_eq u y hy x]
  simp [Completion.coe_toComplL]

theorem familyB (f : StrongDual 𝕜 E) :
    ∃ u : ℕ → E, InnerCauchy 𝕜 u ∧ ∀ x, innerLimit 𝕜 u x = f x := by
  set g : StrongDual 𝕜 (Completion E) := f.extend Completion.toComplL
  set y := (InnerProductSpace.toDual 𝕜 (Completion E)).symm g
  have hmem : y ∈ closure (Set.range ((↑) : E → Completion E)) := by
    rw [Completion.denseRange_coe.closure_range]; trivial
  obtain ⟨v, hv, hvy⟩ := mem_closure_iff_seq_limit.1 hmem
  choose u hu using hv
  have hconv : Tendsto (fun n => (u n : Completion E)) atTop (𝓝 y) := by
    have : (fun n => (u n : Completion E)) = v := funext hu
    rw [this]; exact hvy
  refine ⟨u, (innerCauchy_iff u).2 hconv.cauchySeq, fun x => ?_⟩
  rw [limit_eq u y hconv x, InnerProductSpace.toDual_symm_apply]
  have hd : DenseRange (Completion.toComplL (𝕜 := 𝕜) (E := E)) := by
    rw [Completion.coe_toComplL]; exact Completion.denseRange_coe
  have hi : IsUniformInducing (Completion.toComplL (𝕜 := 𝕜) (E := E)) := by
    rw [Completion.coe_toComplL]; exact Completion.isUniformInducing_coe E
  have := ContinuousLinearMap.extend_eq (f := f) (e := Completion.toComplL (𝕜 := 𝕜) (E := E))
    hd hi x
  simpa [Completion.coe_toComplL] using this

end OMA.P199015

open OMA.S_mo_199015 OMA.P199015 TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_mo_199015.main := by
  intro 𝕜 E _ _ _
  apply le_antisymm
  · refine le_iInf fun u => ?_
    obtain ⟨f, hf⟩ := familyA u.1 u.2
    have hc : Continuous (fun x : WeakSpace 𝕜 E => innerLimit 𝕜 u.1 x) := by
      have : (fun x : WeakSpace 𝕜 E => innerLimit 𝕜 u.1 x) =
          fun x : WeakSpace 𝕜 E => (topDualPairing 𝕜 E).flip x f := by
        funext x; exact hf x
      rw [this]
      exact WeakBilin.eval_continuous _ f
    exact continuous_iff_le_induced.1 hc
  · have key : ∀ f : StrongDual 𝕜 E, @Continuous E 𝕜 (weakFromInner 𝕜 E) _
        (fun x : E => (topDualPairing 𝕜 E).flip x f) := by
      intro f
      obtain ⟨u, hu, hf⟩ := familyB f
      have : (fun x : E => (topDualPairing 𝕜 E).flip x f) = innerLimit 𝕜 u := by
        funext x; exact (hf x).symm
      rw [this, continuous_iff_le_induced]
      exact iInf_le_of_le ⟨u, hu⟩ le_rfl
    letI : TopologicalSpace E := weakFromInner 𝕜 E
    exact continuous_id_iff_le.1 (WeakBilin.continuous_of_continuous_eval _ key)
