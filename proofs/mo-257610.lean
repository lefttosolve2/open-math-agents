import OMAStatements.S_mo_257610
import Mathlib
open OMA.S_mo_257610 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_257610.main := by
  intro l hl
  have mem v (f : R l) : f ∈ (point v).asIdeal ↔ aeval v f = 0 := Iff.rfl
  refine ⟨⟨fun v w h => funext fun i => by simpa using congr($h (X i)), fun f => ⟨fun i => f (X i), algHom_ext fun i => by simp⟩⟩, by simp, fun M _ _ => ⟨fun v hv => ⟨Module.mem_support_iff.2 hv, (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 (RingHom.ker_isMaximal_of_surjective _ fun z => ⟨C z, by simp⟩)⟩, fun v _ w _ h => funext fun i => ?_, fun p hp => ?_⟩, ⟨⊥, inferInstance⟩, by rw [Module.support_of_noZeroSMulDivisors]; trivial, fun v h => ?_⟩
  · have := (mem v (X i - C (v i))).2 (by simp)
    rw [h, mem] at this
    simpa [sub_eq_zero, eq_comm] using this
  · obtain ⟨v, hv⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 ((PrimeSpectrum.isClosed_singleton_iff_isMaximal p).1 hp.2)
    obtain rfl : p = point v := PrimeSpectrum.ext (hv.trans (Ideal.ext fun f => mem_vanishingIdeal_singleton_iff v f))
    exact ⟨v, Module.mem_support_iff.1 hp.1, rfl⟩
  · have := (mem v (X ⟨0, hl⟩ - C (v ⟨0, hl⟩))).2 (by simp)
    rw [← h] at this
    simpa using congr(eval (v · + 1) $(Ideal.mem_bot.1 this))
