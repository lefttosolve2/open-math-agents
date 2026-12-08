import Mathlib

/-!
# Gelfand-Kazhdan criterion, exposition by Paul Garrett

Source: https://mathoverflow.net/questions/463585
Credit: @bufoproover

Page 4 of Garrett's exposition states that `B(α ⊗ β) = t(S(β ∗ α))`.
Its proof writes `B(α ⊗ β) = (Tα)(Sβ) = ∫ α(x) t(x · Sβ) dx` and
then uses `R_x⁻¹` on `β` in the integrand. Page 3 instead gives
`S(R_g η) = g · Sη` for every `g ∈ G` and `η ∈ C_c^∞(G)`. The
MathOverflow question asks whether the last integral should use `R_x`
rather than `R_x⁻¹`. The statement below gives the affirmative answer
to that integral question, not the convolution identity printed on
page 4.

The group `G` is second-countable, locally compact, Hausdorff, totally
disconnected, and unimodular. All integrals use the same left and
right invariant Haar measure on `G`. The subgroup `H` is closed and
unimodular, `σ` is a continuous anti-involution preserving `H`, and
`ψ` is a continuous character of `H` with values in the nonzero
complex numbers. The representation `ρ` on `V` is complex, smooth,
irreducible, and admissible. Smoothness means that orbit maps are
locally constant; admissibility means that the fixed space of each
compact open subgroup is finite-dimensional. The nonzero linear
functionals `s` on `V` and `t` on its smooth dual are `H`-equivariant
for `ψ` and `ψ ∘ σ`, respectively.

The smooth dual consists of the algebraic linear functionals with
locally constant orbit map for the contragredient action
`(g · w)(v) = w(ρ(g⁻¹)v)`. The smooth bidual is obtained by repeating
this construction. The defining equations are
`(Sη)(v) = ∫ η(y) s(ρ(y)v) dy` and
`(Tα)(w) = ∫ α(x) t(x · w) dx`, with `T` valued in the smooth
bidual. The pairing defining `B` is evaluation of `Tα` on `Sβ`,
extended linearly to the tensor product. Here a pure tensor represents
the test function `(x, y) ↦ α(x) β(y)` on `G × G`.

The variables `α` and `β` range over all complex-valued, locally
constant, compactly supported functions on `G`. Right translation is
`(R_g η)(y) = η(y g)`. The claimed identity is
`B(α ⊗ β) = ∫ α(x) t(S(R_x β)) dx`.
-/

namespace OMA.S_mo_463585

open MeasureTheory TopologicalSpace

noncomputable def testFunctions (X : Type*) [TopologicalSpace X] :
    Submodule ℂ (X → ℂ) where
  carrier := {f | IsLocallyConstant f ∧ HasCompactSupport f}
  zero_mem' := by
    change IsLocallyConstant (0 : X → ℂ) ∧ HasCompactSupport (0 : X → ℂ)
    exact ⟨IsLocallyConstant.zero, by simp [HasCompactSupport]⟩
  add_mem' := by
    intro f g hf hg
    change IsLocallyConstant f ∧ HasCompactSupport f at hf
    change IsLocallyConstant g ∧ HasCompactSupport g at hg
    exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := by
    intro c f hf
    change IsLocallyConstant f ∧ HasCompactSupport f at hf
    refine ⟨?_, ?_⟩
    · change IsLocallyConstant (fun x : X => c • f x)
      intro A
      exact hf.1 ((fun z : ℂ => c • z) ⁻¹' A)
    · change HasCompactSupport (fun x : X => c • f x)
      exact HasCompactSupport.smul_left (f := fun _ : X => c) hf.2

noncomputable def rightTranslate {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (g : G) (η : testFunctions G) : testFunctions G := by
  let e := Homeomorph.mulRight g
  have hη : IsLocallyConstant η.1 ∧ HasCompactSupport η.1 := η.2
  refine ⟨η.1 ∘ e, ?_⟩
  change IsLocallyConstant (η.1 ∘ e) ∧ HasCompactSupport (η.1 ∘ e)
  refine ⟨?_, hη.2.comp_homeomorph e⟩
  intro A
  exact (hη.1 A).preimage e.continuous

noncomputable def smoothPart {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G W) : Subrepresentation ρ where
  toSubmodule :=
    { carrier := {w | IsLocallyConstant (fun g : G => ρ g w)}
      zero_mem' := by
        change IsLocallyConstant (fun g : G => ρ g (0 : W))
        have heq : (fun g : G => ρ g (0 : W)) = (0 : G → W) := by
          funext g
          change ρ g (0 : W) = 0
          exact map_zero (ρ g)
        rw [heq]
        exact IsLocallyConstant.zero
      add_mem' := by
        intro v w hv hw
        change IsLocallyConstant (fun g : G => ρ g v) at hv
        change IsLocallyConstant (fun g : G => ρ g w) at hw
        change IsLocallyConstant (fun g : G => ρ g (v + w))
        have heq : (fun g : G => ρ g (v + w)) =
            ((fun g : G => ρ g v) + (fun g : G => ρ g w)) := by
          funext g
          change ρ g (v + w) = ρ g v + ρ g w
          exact map_add (ρ g) v w
        rw [heq]
        exact hv.add hw
      smul_mem' := by
        intro c w hw
        change IsLocallyConstant (fun g : G => ρ g w) at hw
        change IsLocallyConstant (fun g : G => ρ g (c • w))
        simp only [map_smul]
        intro A
        exact hw ((fun z : W => c • z) ⁻¹' A) }
  apply_mem_toSubmodule := by
    intro g w hw
    change IsLocallyConstant (fun x : G => ρ x w) at hw
    change IsLocallyConstant (fun x : G => ρ x (ρ g w))
    have heq : (fun x : G => ρ x (ρ g w)) = (fun x : G => ρ (x * g) w) := by
      funext x
      exact (congrArg (fun f : Module.End ℂ W => f w) (map_mul ρ x g)).symm
    rw [heq]
    intro A
    exact (hw A).preimage (continuous_id.mul continuous_const :
      Continuous (fun x : G => x * g))

noncomputable def smoothDual {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Submodule ℂ (Module.Dual ℂ V) :=
  (smoothPart ρ.dual).toSubmodule

noncomputable def smoothDualRepresentation {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Representation ℂ G ↥(smoothDual ρ) :=
  (smoothPart ρ.dual).toRepresentation

noncomputable def tensorPairing {M D : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup D] [Module ℂ D]
    (S : M →ₗ[ℂ] D) (T : M →ₗ[ℂ] Module.Dual ℂ D) :
    TensorProduct ℂ M M →ₗ[ℂ] ℂ :=
  TensorProduct.lift (((LinearMap.llcomp ℂ M D ℂ).flip S).comp T)

theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
      [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (H : Subgroup G) (_hH : IsClosed (H : Set G))
      (_hHUnimodular : letI : MeasurableSpace H := borel H
                        ∃ ν : Measure H, ν.IsHaarMeasure ∧ ν.IsMulRightInvariant)
      (σ : G → G) (_hσCont : Continuous σ) (_hσInv : Function.Involutive σ)
      (_hσMul : ∀ a b : G, σ (a * b) = σ b * σ a)
      (hσH : ∀ h : H, σ h.1 ∈ H)
      (ψ : H →* ℂˣ) (_hψ : Continuous (fun h : H => (ψ h : ℂ)))
      (V : Type*) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ G V)
      (_hSmooth : ∀ v : V, IsLocallyConstant (fun g : G => ρ g v))
      (_hIrred : Representation.IsIrreducible ρ)
      (_hAdm : ∀ K : Subgroup G, IsCompact (K : Set G) → IsOpen (K : Set G) →
        FiniteDimensional ℂ ↥(Representation.invariants (ρ.comp K.subtype)))
      (s : Module.Dual ℂ V) (t : Module.Dual ℂ ↥(smoothDual ρ))
      (_hs : s ≠ 0) (_ht : t ≠ 0)
      (_hsEquiv : ∀ (h : H) (v : V), s (ρ h.1 v) = (ψ h : ℂ) * s v)
      (_htEquiv : ∀ (h : H) (w : smoothDual ρ),
        t (smoothDualRepresentation ρ h.1 w) = (ψ ⟨σ h.1, hσH h⟩ : ℂ) * t w)
      (S : testFunctions G →ₗ[ℂ] ↥(smoothDual ρ))
      (T : testFunctions G →ₗ[ℂ] ↥(smoothDual (smoothDualRepresentation ρ)))
      (_hS : ∀ (η : testFunctions G) (v : V),
        (S η).1 v = ∫ y, η.1 y * s (ρ y v) ∂μ)
      (_hT : ∀ (α : testFunctions G) (w : smoothDual ρ),
        (T α).1 w = ∫ x, α.1 x * t (smoothDualRepresentation ρ x w) ∂μ)
      (α β : testFunctions G),
      let B := tensorPairing S ((smoothDual (smoothDualRepresentation ρ)).subtype.comp T)
      B (TensorProduct.tmul ℂ α β) = ∫ x, α.1 x * t (S (rightTranslate x β)) ∂μ := by
  sorry

end OMA.S_mo_463585
