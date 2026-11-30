import OMAStatements.S_mo_111079
import Mathlib

namespace OMA.P_mo_111079

open OMA.S_mo_111079

private theorem secondAdjoint_apply_inclusion {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X →L[𝕜] X) (x : X) :
    adjoint (adjoint T) (NormedSpace.inclusionInDoubleDual 𝕜 X x) =
      NormedSpace.inclusionInDoubleDual 𝕜 X (T x) := by
  ext f
  rfl

private theorem separateClosedSubspace {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (V : Submodule 𝕜 E) (hV : IsClosed (V : Set E))
    (z : E) (hz : z ∉ V) : ∃ g : StrongDual 𝕜 E, g z ≠ 0 ∧ ∀ y ∈ V, g y = 0 := by
  letI : IsClosed (V : Set E) := hV
  have hquot (y : E) : V.mkQL y = 0 ↔ y ∈ V := by
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨l, hl⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) ((hquot z).not.mpr hz)
  refine ⟨l.comp V.mkQL, hl, ?_⟩
  intro y hy
  change l (V.mkQL y) = 0
  rw [(hquot y).mpr hy, map_zero]

end OMA.P_mo_111079

open OMA.S_mo_111079 OMA.P_mo_111079 ContinuousLinearMapWOT

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_111079.main := by
  intro 𝕜 X _ _ _ _ hnr
  let E := Bidual 𝕜 X
  let j : X →L[𝕜] E := NormedSpace.inclusionInDoubleDual 𝕜 X
  let V : Submodule 𝕜 E := LinearMap.range j.toLinearMap
  have hnV : ¬ ∀ z : E, z ∈ V := hnr
  obtain ⟨z, hz⟩ := not_forall.mp hnV
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    exact hz V.zero_mem
  obtain ⟨f, hf⟩ := DFunLike.ne_iff.mp hz0
  have hf0 : f ≠ 0 := by
    intro he
    apply hf
    simp [he]
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hf0
  have hx0 : f x ≠ 0 := by simpa only [_root_.zero_apply] using hx

  -- The quotient by the canonical copy of X gives a separating functional on the bidual.
  have hj : Isometry (j : X → E) := (NormedSpace.inclusionInDoubleDualLi (E := X) 𝕜).isometry
  have hc : IsComplete (Set.range (j : X → E)) := hj.isUniformInducing.isComplete_range
  have hV : IsClosed (V : Set E) := hc.isClosed
  have hSep : ∃ g : StrongDual 𝕜 E, g z ≠ 0 ∧ ∀ y ∈ V, g y = 0 :=
    separateClosedSubspace (𝕜 := 𝕜) (E := E) V hV z hz
  obtain ⟨g, hgz, hgV⟩ := hSep
  let A : E →L[𝕜] E := (ContinuousLinearMap.apply 𝕜 𝕜 f).smulRight z

  have hW : ¬ DenseRange (fun T : X →L[𝕜] X => (ofCLM (adjoint (adjoint T)) :
      E →WOT[𝕜] E)) := by
    intro hd
    let Z : Set (E →WOT[𝕜] E) := {T | g (T (j x)) = 0}
    have hFunctional : Continuous (fun T : E →WOT[𝕜] E => g (T (j x))) :=
      continuous_dual_apply (σ := RingHom.id 𝕜) (E := E) (F := E) (j x) g
    have hClosed : IsClosed Z := isClosed_eq hFunctional continuous_const
    have hSub : Set.range (fun T : X →L[𝕜] X =>
        (ofCLM (adjoint (adjoint T)) : E →WOT[𝕜] E)) ⊆ Z := by
      rintro _ ⟨T, rfl⟩
      change g (adjoint (adjoint T) (j x)) = 0
      rw [show adjoint (adjoint T) (j x) = j (T x) from secondAdjoint_apply_inclusion T x]
      exact hgV _ ⟨T x, rfl⟩
    have hA := closure_minimal hSub hClosed (hd (ofCLM A))
    change g (A (j x)) = 0 at hA
    rw [show A (j x) = f x • z from rfl, map_smul, smul_eq_mul] at hA
    exact (mul_ne_zero hx0 hgz) hA

  refine ⟨hW, ?_⟩
  letI : TopologicalSpace (E →L[𝕜] E) := strongOperatorTopology 𝕜 E
  change ¬ DenseRange (fun T : X →L[𝕜] X => adjoint (adjoint T))
  intro hS
  let toWeak := fun T : E →L[𝕜] E => (ofCLM T : E →WOT[𝕜] E)
  have hEval : Continuous (fun T : E →L[𝕜] E => (T : E → E)) := continuous_induced_dom
  have hCont : Continuous toWeak := by
    apply continuous_of_dual_apply_continuous
    intro y k
    have hAt : Continuous (fun T : E →L[𝕜] E => T y) := (continuous_pi_iff.mp hEval) y
    change Continuous (fun T : E →L[𝕜] E => k (T y))
    exact k.continuous.comp hAt
  have hSurj : Function.Surjective toWeak := by
    rintro ⟨T⟩
    exact ⟨T, rfl⟩
  exact hW (hSurj.denseRange.comp hS hCont)
