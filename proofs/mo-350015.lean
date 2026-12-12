import OMAStatements.S_mo_350015
open OMA.S_mo_350015
open Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_350015.main := by
  constructor
  · intro c P
    by_cases hc : c = 0
    · subst c
      haveI : Subsingleton (Localization.Away (0 : ℂ)) := IsLocalization.subsingleton (Submonoid.mem_powers (0 : ℂ))
      exact ⟨1, 0, Subsingleton.elim _ _, P.isPrime.one_notMem, fun Q _ => Q.asIdeal.zero_mem⟩
    · exact ⟨1, 1, rfl, P.isPrime.one_notMem, fun Q h => (Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (isUnit_iff_ne_zero.mpr hc))).elim⟩
  · intro h
    let P : PrimeSpectrum (Polynomial ℂ) := ⟨RingHom.ker (evalRingHom 0), RingHom.ker_isPrime _⟩
    obtain ⟨a,b,e,ha,hb⟩ := h P
    have hinj := IsLocalization.injective (Localization.Away (X : Polynomial ℂ)) (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero : (X : Polynomial ℂ) ≠ 0))
    apply ha
    rw [hinj e]
    apply hb P
    change eval 0 X = 0
    simp
