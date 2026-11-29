import OMAStatements.S_oeis_a339979
import Mathlib

namespace OMA.S_oeis_a339979

theorem proper_witness : IsCorefulHalfZumkeller 3375 := by
  unfold IsCorefulHalfZumkeller HasEqualSumPartition
  refine ⟨{75,135,1125}, {15,45,225,375,675}, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

theorem sum_core : (∑ d ∈ corefulDivisors 3375, d) = 6045 := by
  unfold corefulDivisors
  decide +kernel

theorem no_full : ¬ IsCorefulZumkeller 3375 := by
  rintro ⟨A,B,_,_,hdis,hunion,hsum⟩
  have hu := Finset.sum_union hdis (f := fun d : ℕ => d)
  rw [hunion, sum_core] at hu
  omega

end OMA.S_oeis_a339979

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a339979.main) := by
  intro h
  have he := h.2 3375 (by decide)
  exact OMA.S_oeis_a339979.no_full (he.mpr OMA.S_oeis_a339979.proper_witness)