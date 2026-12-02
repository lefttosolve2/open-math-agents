import OMAStatements.S_mo_40590
import Mathlib

/-!
Disproof for mo-40590: on `ℂ × ℂ` with the sup norm take `K (a, b) = (-b, 0)`. `K² = 0`, so the
spectrum of `K` is `{0}` and `d(S, -1)⁻¹ = 1`, while `(I + K)⁻¹ (a, b) = (a + b, b)` sends
`(1, 1)` to `(2, 1)`, so its norm is at least `2`.
-/

namespace OMA.P_mo_40590

noncomputable def J : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem J_apply (x : ℂ × ℂ) : J x = (x.2, 0) := rfl

theorem JJ : J * J = 0 := by
  ext x <;> simp [J_apply]

theorem spec_sub : spectrum ℂ (-J) ⊆ {0} := by
  intro r hr
  by_contra h0
  rw [Set.mem_singleton_iff] at h0
  apply (spectrum.mem_iff.1 hr)
  refine ⟨⟨algebraMap ℂ _ r - -J, r⁻¹ • 1 - (r⁻¹ ^ 2) • J, ?_, ?_⟩, rfl⟩ <;>
  refine ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_ <;>
  simp [J_apply, Algebra.algebraMap_eq_smul_one] <;> field_simp <;> ring

end OMA.P_mo_40590

open OMA.P_mo_40590 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_40590.main) := by
  intro h
  have hcomp : IsCompactOperator (-J) := isCompactOperator_of_locallyCompactSpace_dom _
  have hinj : Function.Injective (ContinuousLinearMap.id ℂ (ℂ × ℂ) + -J) := by
    intro x y hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    simp [J_apply] at h1 h2
    exact Prod.ext (by rw [h2] at h1; simpa using h1) h2
  obtain ⟨L, hL1, hL2, hLn⟩ := h (ℂ × ℂ) (-J) hcomp hinj
  have hS : spectrum ℂ (-J) = {0} := by
    obtain ⟨z, hz⟩ := spectrum.nonempty (-J)
    have := spec_sub hz
    rw [Set.mem_singleton_iff] at this
    subst this
    exact Set.Subset.antisymm spec_sub (Set.singleton_subset_iff.2 hz)
  rw [hS, Metric.infDist_singleton] at hLn
  norm_num at hLn
  have hLe : L = ContinuousLinearMap.id ℂ (ℂ × ℂ) + J := by
    have e : (ContinuousLinearMap.id ℂ (ℂ × ℂ) + -J).comp (ContinuousLinearMap.id ℂ (ℂ × ℂ) + J) =
        ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      refine ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_ <;> simp [J_apply]
    calc L = L.comp ((ContinuousLinearMap.id ℂ (ℂ × ℂ) + -J).comp
          (ContinuousLinearMap.id ℂ (ℂ × ℂ) + J)) := by rw [e]; rfl
      _ = ContinuousLinearMap.id ℂ (ℂ × ℂ) + J := by
          rw [← ContinuousLinearMap.comp_assoc, hL1]; rfl
  have hb := L.le_opNorm ((1 : ℂ), (1 : ℂ))
  subst hLe
  rw [hLn] at hb
  simp [J_apply, Prod.norm_def] at hb
  norm_num at hb
