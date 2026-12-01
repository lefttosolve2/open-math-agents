import OMAStatements.S_mo_160530
import Mathlib

open OMA.S_mo_160530

namespace am17_160530

instance (m : ℕ) (M : Fin m → Fin 4 → Bool) : Decidable (Ortho M) := by
  unfold Ortho; infer_instance

lemma ext0 : ∀ M : Fin 0 → Fin 4 → Bool, Ortho M → ∃ r : Fin 4 → Bool, ∀ i, dot r (M i) = 0 := by
  decide +kernel
lemma ext1 : ∀ M : Fin 1 → Fin 4 → Bool, Ortho M → ∃ r : Fin 4 → Bool, ∀ i, dot r (M i) = 0 := by
  decide +kernel
set_option maxRecDepth 1000000 in
lemma ext2 : ∀ M : Fin 2 → Fin 4 → Bool, Ortho M → ∃ r : Fin 4 → Bool, ∀ i, dot r (M i) = 0 := by
  decide +kernel
set_option maxRecDepth 1000000 in
lemma ext3 : ∀ M : Fin 3 → Fin 4 → Bool, Ortho M → ∃ r : Fin 4 → Bool, ∀ i, dot r (M i) = 0 := by
  decide +kernel

def H : Fin 4 → Fin 4 → Bool :=
  ![![true, true, true, true], ![true, false, true, false],
    ![true, true, false, false], ![true, false, false, true]]

lemma H_ortho : Ortho H := by unfold Ortho H dot sgn; decide +kernel
lemma H_max : ¬ ∃ r : Fin 4 → Bool, ∀ i, dot r (H i) = 0 := by
  unfold H dot sgn; decide +kernel

end am17_160530

theorem OMA.solution : type_of% @OMA.S_mo_160530.main := by
  constructor
  · exact ⟨am17_160530.H, am17_160530.H_ortho, am17_160530.H_max⟩
  · rintro m ⟨M, hO, hN⟩
    by_contra hlt
    have : m < 4 := by omega
    interval_cases m
    · exact hN (am17_160530.ext0 M hO)
    · exact hN (am17_160530.ext1 M hO)
    · exact hN (am17_160530.ext2 M hO)
    · exact hN (am17_160530.ext3 M hO)
