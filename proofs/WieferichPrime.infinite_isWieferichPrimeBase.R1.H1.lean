import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R1
import Mathlib

open Filter Asymptotics WieferichPrime

theorem OMA.solution : OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1.H1 := by
  unfold OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R1.H1
  intro h a
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨N, hN⟩ := h a ((({p : ℕ | IsWieferichPrimeBase a p})).ncard + 1)
  have h2 : (({p : ℕ | IsWieferichPrimeBase a p}) ∩ Set.Iio N).ncard ≤ (({p : ℕ | IsWieferichPrimeBase a p})).ncard :=
    Set.ncard_le_ncard Set.inter_subset_left hfin
  omega
