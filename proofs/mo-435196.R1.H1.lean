import OMAReductions.R_mo_435196_R1
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Support

namespace NeumannTranslation435196

open OMA.S_mo_435196 MeasureTheory Set
open scoped ContDiff

theorem translate_measure (Ω : Set Plane) (a : Plane) :
    MeasurePreserving (fun z : Plane => z+a)
      (volume.restrict ((fun z => z+a) ⁻¹' Ω)) (volume.restrict Ω) :=
  (measurePreserving_add_right volume a).restrict_preimage_emb
    (Homeomorph.addRight a).measurableEmbedding Ω

theorem translated_eigen {Ω : Set Plane} (a : Plane) {lam : ℝ} {u : Plane → ℝ}
    (h : isNeumannEigenfunction Ω lam u) :
    isNeumannEigenfunction ((fun z => z+a) ⁻¹' Ω) lam (fun z => u (z+a)) := by
  let D := (fun z : Plane => z+a) ⁻¹' Ω
  let τ := Homeomorph.addRight a
  let τinv := Homeomorph.addRight (-a)
  have hμ := translate_measure Ω a
  have integrate (f : Plane → ℝ) :
      (∫ z in D, f (z+a)) = ∫ y in Ω, f y :=
    hμ.integral_comp τ.measurableEmbedding f
  obtain ⟨hu, hlu, hnorm, g, hlg, hweak, htest⟩ := h
  refine ⟨hu.comp τ.continuous.continuousOn (fun _ hz => hz),
    hlu.comp_measurePreserving hμ, ?_, fun z => g (z+a), hlg.comp_measurePreserving hμ, ?_, ?_⟩
  · exact (integrate (fun z => u z ^ 2)).trans hnorm
  · intro φ hφsmooth hφcomp hφsub e
    let ψ (z : Plane) := φ (z + -a)
    have hψsmooth : ContDiff ℝ ∞ ψ := hφsmooth.comp (contDiff_id.add contDiff_const)
    have hψcomp : HasCompactSupport ψ := HasCompactSupport.comp_homeomorph hφcomp τinv
    have hψsub : tsupport ψ ⊆ Ω := by
      change tsupport (φ ∘ τinv) ⊆ Ω
      rw [tsupport_comp_eq_preimage φ τinv]
      intro z hz
      have h := hφsub hz
      change (z + -a) + a ∈ Ω at h
      simpa only [neg_add_cancel_right] using h
    have heq := hweak ψ hψsmooth hψcomp hψsub e
    have hψ (z : Plane) : ψ (z+a) = φ z := by simp [ψ]
    have hdψ (z : Plane) : fderiv ℝ ψ (z+a) = fderiv ℝ φ z := by
      unfold ψ
      rw [fderiv_comp_add_right, add_neg_cancel_right]
    have hleft := integrate (fun z => u z * (fderiv ℝ ψ z) e)
    have hright := integrate (fun z => ψ z * inner ℝ (g z) e)
    rw [show (fun z => u (z+a) * (fderiv ℝ ψ (z+a)) e) =
      (fun z => u (z+a) * (fderiv ℝ φ z) e) from funext (fun z => by rw [hdψ])] at hleft
    rw [show (fun z => ψ (z+a) * inner ℝ (g (z+a)) e) =
      (fun z => φ z * inner ℝ (g (z+a)) e) from funext (fun z => by rw [hψ])] at hright
    exact hleft.trans (heq.trans (congrArg Neg.neg hright).symm)
  · intro φ hφ
    let ψ (z : Plane) := φ (z + -a)
    have hψsmooth : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.add contDiff_const)
    have hψ (z : Plane) : ψ (z+a) = φ z := by simp [ψ]
    have hdψ (z : Plane) : gradient ψ (z+a) = gradient φ z := by
      have hd : fderiv ℝ ψ (z+a) = fderiv ℝ φ z := by
        unfold ψ
        rw [fderiv_comp_add_right, add_neg_cancel_right]
      simp only [gradient, hd]
    have heq := htest ψ hψsmooth
    have hleft := integrate (fun z => inner ℝ (g z) (gradient ψ z))
    have hright := integrate (fun z => u z * ψ z)
    rw [show (fun z => inner ℝ (g (z+a)) (gradient ψ (z+a))) =
      (fun z => inner ℝ (g (z+a)) (gradient φ z)) from funext (fun z => by rw [hdψ])] at hleft
    rw [show (fun z => u (z+a) * ψ (z+a)) =
      (fun z => u (z+a) * φ z) from funext (fun z => by rw [hψ])] at hright
    exact hleft.trans (heq.trans (congrArg (fun t => lam*t) hright).symm)

theorem translated_first {Ω : Set Plane} (a : Plane) {u : Plane → ℝ}
    (h : isFirstNeumannEigenfunction Ω u) :
    isFirstNeumannEigenfunction ((fun z => z+a) ⁻¹' Ω) (fun z => u (z+a)) := by
  obtain ⟨lam, hlam, he, hmin⟩ := h
  refine ⟨lam, hlam, translated_eigen a he, ?_⟩
  intro ν w hν hw
  refine hmin ν (fun z => w (z + -a)) hν ?_
  simpa only [preimage_preimage, Function.comp_apply, neg_add_cancel_right, preimage_id'] using
    translated_eigen (-a) hw

end NeumannTranslation435196

open OMA.S_mo_435196 NeumannTranslation435196 MeasureTheory Set

theorem OMA.solution : OMA.R_mo_435196_R1.H1 := by
  intro Ω a u _
  refine ⟨⟨?_, translated_first a⟩, ?_⟩
  · intro h
    simpa only [preimage_preimage, Function.comp_apply, neg_add_cancel_right, preimage_id'] using
      translated_first (-a) h
  · exact (IsometryEquiv.addRight a).hausdorffMeasure_preimage 1 (Ω ∩ {z | u z = 0})
