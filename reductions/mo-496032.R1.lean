import OMAStatements.S_mo_496032

/-!
A coherent normal separates coincident points of every safe slice.
Retaining the time coordinate makes the entire normal trace a closed
embedding. The two remaining steps concern ambient topological
isotopy of the projected endpoints and smoothing with those endpoints fixed.
-/

namespace OMA.R_mo_496032_R1

open OMA.S_mo_496032 Set
open scoped Manifold ContDiff

private theorem normal_trace_embedding {S : Type} [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace E2 S] (F ν : ℝ → S → E3) (hF : SmoothFamily F)
    (hν : ContinuousOn (fun p : ℝ × S => ν p.1 p.2) (Icc 0 1 ×ˢ univ))
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : S, x ≠ y → F t x = F t y → ν t x ≠ ν t y) :
    Topology.IsEmbedding (fun p : unitInterval × S =>
      (p.1, F p.1 p.2, ν p.1 p.2)) := by
  have hmap : Continuous (fun p : unitInterval × S => ((p.1 : ℝ), p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hstrip (p : unitInterval × S) : ((p.1 : ℝ), p.2) ∈ Icc 0 1 ×ˢ (univ : Set S) :=
    ⟨p.1.property, mem_univ _⟩
  have hpos : Continuous (fun p : unitInterval × S => F p.1 p.2) :=
    hF.continuousOn.comp_continuous hmap hstrip
  have hnormal : Continuous (fun p : unitInterval × S => ν p.1 p.2) :=
    hν.comp_continuous hmap hstrip
  apply ((continuous_fst.prodMk (hpos.prodMk hnormal)).isClosedEmbedding ?_).isEmbedding
  rintro ⟨s, x⟩ ⟨t, y⟩ heq
  have htime : s = t := congrArg Prod.fst heq
  subst t
  have hf : F (s : ℝ) x = F (s : ℝ) y := congrArg (fun p => p.2.1) heq
  have hn : ν (s : ℝ) x = ν (s : ℝ) y := congrArg (fun p => p.2.2) heq
  have hxy : x = y := by
    by_contra hne
    exact hsep s s.property x y hne hf hn
  exact Prod.ext rfl hxy

/-- Obtain an ambient topological isotopy from a family with an embedded
normal trace. The ambient homeomorphism preserves the time coordinate. -/
def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (F ν : ℝ → S → E3), SmoothFamily F →
    (∀ t ∈ Icc (0 : ℝ) 1, IsImmersion (F t)) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : S, ‖ν t x‖ = 1 ∧
      ∀ v : TangentSpace (𝓘(ℝ, E2)) x,
        inner ℝ (ν t x) (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F t) x v) = 0) →
    Topology.IsEmbedding (fun p : unitInterval × S => (p.1, F p.1 p.2, ν p.1 p.2)) →
    Topology.IsEmbedding (F 0) → Topology.IsEmbedding (F 1) →
    ∃ A : (unitInterval × E3) ≃ₜ (unitInterval × E3),
      (∀ p, (A p).1 = p.1) ∧ (∀ z : E3, A (0, z) = (0, z)) ∧
      ∀ x : S, A (1, F 0 x) = (1, F 1 x)

/-- Smooth an ambient topological isotopy between smooth embeddings, keeping
both endpoint maps fixed. -/
def H2 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (f g : S → E3), IsImmersion f → IsImmersion g →
    Topology.IsEmbedding f → Topology.IsEmbedding g →
    (∃ A : (unitInterval × E3) ≃ₜ (unitInterval × E3),
      (∀ p, (A p).1 = p.1) ∧ (∀ z : E3, A (0, z) = (0, z)) ∧
      ∀ x : S, A (1, f x) = (1, g x)) →
    ∃ H : ℝ → S → E3, SmoothFamily H ∧ H 0 = f ∧ H 1 = g ∧
      ∀ t ∈ Icc (0 : ℝ) 1, IsImmersion (H t) ∧ Topology.IsEmbedding (H t)

theorem main : H1 → H2 → type_of% @OMA.S_mo_496032.main := by
  intro hambient hsmooth S _ _ _ _ _ _ _ F hsafe h0 h1
  rcases hsafe with ⟨hF, himm, ν, hν, hnormal, hsep⟩
  have htrace := normal_trace_embedding F ν hF hν hsep
  have hA := hambient S F ν hF himm hnormal htrace h0 h1
  exact hsmooth S (F 0) (F 1) (himm 0 ⟨le_rfl, zero_le_one⟩) (himm 1 ⟨zero_le_one, le_rfl⟩)
    h0 h1 hA

end OMA.R_mo_496032_R1
