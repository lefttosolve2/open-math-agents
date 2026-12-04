import OMAReductions.R_oeis_a216539_R1
import Mathlib

/-!
# Step `oeis-a216539.R1.H1`: Prime `37` Ends No 3-Term Prime Arithmetic Progression
-/

theorem OMA.solution : OMA.R_oeis_a216539_R1.H1 := by
  unfold OMA.R_oeis_a216539_R1.H1 OMA.S_oeis_a216539.NoAPPrimes OMA.S_oeis_a216539.HasAP
  refine ⟨by decide, ?_⟩
  rintro ⟨d, hd0, hap⟩
  have hp1 : (37 - d * 1).Prime := hap 1 (by decide)
  have hp2 : (37 - d * 2).Prime := hap 2 (by decide)
  have hd19 : d < 19 := by
    by_contra hgt
    have hz : 37 - d * 2 = 0 := by omega
    rw [hz] at hp2
    exact Nat.not_prime_zero hp2
  have hno : ∀ k : Fin 19, 0 < k.val → ¬ ((37 - k.val * 1).Prime ∧ (37 - k.val * 2).Prime) := by
    decide +kernel
  exact hno ⟨d, hd19⟩ hd0 ⟨hp1, hp2⟩
