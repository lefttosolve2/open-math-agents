import OMAStatements.S_mo_99150
import Mathlib

open Polynomial

 theorem OMA.solution : type_of% @OMA.S_mo_99150.main := by
  intro f g hf hg
  have hfi : Function.Injective (aeval f : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ) := by
    intro p q hpq
    have hzero : (p - q).comp f = 0 := by
      rw [Polynomial.comp_eq_aeval]
      grind
    rcases Polynomial.comp_eq_zero_iff.mp hzero with hzero | hconst
    · exact sub_eq_zero.mp hzero
    · exact False.elim (hf hconst.2)
  have hgi : Function.Injective (aeval g : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ) := by
    intro p q hpq
    have hzero : (p - q).comp g = 0 := by
      rw [Polynomial.comp_eq_aeval]
      grind
    rcases Polynomial.comp_eq_zero_iff.mp hzero with hzero | hconst
    · exact sub_eq_zero.mp hzero
    · exact False.elim (hg hconst.2)
  have hfr : Algebra.adjoin ℚ {f} = (aeval f).range := by
    simpa using (Algebra.adjoin_singleton_eq_range_aeval ℚ f)
  have hgr : Algebra.adjoin ℚ {g} = (aeval g).range := by
    simpa using (Algebra.adjoin_singleton_eq_range_aeval ℚ g)
  let ef := AlgEquiv.ofInjective (aeval f) hfi
  let eg := AlgEquiv.ofInjective (aeval g) hgi
  rw [hfr, hgr]
  exact ⟨ef.symm.trans eg⟩
