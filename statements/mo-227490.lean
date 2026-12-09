import Mathlib

/-!
# Borel sigma algebras of the strong and weak operator topologies
Source: https://mathoverflow.net/questions/227490

The question asks whether the strong and weak operator topologies on the bounded
operators on a nonseparable Hilbert space generate the same sigma algebra.
They differ on every nonseparable real or complex Hilbert space. We compare
the Borel structures of Mathlib's pointwise-convergence and weak-operator
spaces by pulling both back to the continuous linear endomorphisms through
their canonical identifications. No posted answer or published proof was found.
-/

namespace OMA.S_mo_227490

theorem main :
    ∀ (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
      [InnerProductSpace 𝕜 H] [CompleteSpace H],
    ¬ TopologicalSpace.SeparableSpace H →
    MeasurableSpace.comap
        (fun A : H →L[𝕜] H =>
          ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H A)
        (borel (H →Lₚₜ[𝕜] H)) ≠
      MeasurableSpace.comap (fun A : H →L[𝕜] H => ContinuousLinearMapWOT.ofCLM A)
        (borel (H →WOT[𝕜] H)) := by
  sorry

end OMA.S_mo_227490
