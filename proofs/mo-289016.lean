import OMAStatements.S_mo_289016
import Mathlib
namespace OMA.Aux_mo_289016

theorem scalar (a : ℂ →L[ℂ] ℂ) : a = (a 1) • (1 : ℂ →L[ℂ] ℂ) :=
  ContinuousLinearMap.ext_ring (by simp)

end OMA.Aux_mo_289016

set_option synthInstance.maxHeartbeats 200000 in
theorem OMA.solution : type_of% @OMA.S_mo_289016.main := by
  intro h
  have key := h ℂ ((Real.sqrt 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) 1 one_ne_zero ?_ ?_ ?_
  · obtain ⟨S, hS, ⟨e⟩⟩ := key
    let s : StarAlgebra.elemental ℂ S := ⟨S, StarAlgebra.elemental.self_mem ℂ S⟩
    obtain ⟨c, hc⟩ : ∃ c : ℂ, (e.symm s).val = c • (1 : ℂ →L[ℂ] ℂ) :=
      ⟨_, OMA.Aux_mo_289016.scalar _⟩
    have h1 : e.symm s = algebraMap ℂ _ c := by
      apply Subtype.ext
      simpa [Algebra.algebraMap_eq_smul_one] using hc
    have h2 : s = algebraMap ℂ _ c := by
      calc s = e (e.symm s) := (e.apply_symm_apply s).symm
        _ = _ := by rw [h1]; exact AlgHomClass.commutes e c
    have h3 : S = c • (1 : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) := by
      have := congrArg Subtype.val h2
      simpa [s, Algebra.algebraMap_eq_smul_one] using this
    have h4 := (hS (lp.single 2 0 (1:ℂ))).2 0
    rw [h3] at h4
    simp at h4
  · simp
  · simp
  · ext z
    simp
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
