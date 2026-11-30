import OMAReductions.R_oeis_a216496_R1
import Mathlib

-- Step oeis-a216496.R1.H1: hypothesis H1 of reduction oeis-a216496.R1
-- Credit: @ehsanmok

open OMA.S_oeis_a216496

namespace OMA.A216496H1

/-- Below 576 = 24^2, primality only needs trial divisors below 24. -/
theorem prime_iff_small {p : ℕ} (hp : p < 576) :
    Nat.Prime p ↔ 2 ≤ p ∧ ∀ m < 24, 2 ≤ m → m < p → ¬ m ∣ p := by
  constructor
  · intro h
    refine ⟨h.two_le, fun m _ hm2 hmp hdvd => ?_⟩
    rcases (Nat.dvd_prime h).1 hdvd with h' | h' <;> omega
  · rintro ⟨h2, hm⟩
    by_contra hnp
    have hmf := Nat.minFac_sq_le_self (by omega) hnp
    have hmin2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
    have hmfp : p.minFac < p := (Nat.not_prime_iff_minFac_lt h2).1 hnp
    have hlt : p.minFac < 24 := by nlinarith
    exact hm _ hlt hmin2 hmfp (Nat.minFac_dvd p)

/-- A kernel-friendly decision procedure for primality. -/
def decPrime (p : ℕ) : Decidable (Nat.Prime p) :=
  if h : p < 576 then decidable_of_iff _ (prime_iff_small h).symm else Nat.decidablePrime p

/-- A kernel-friendly decision procedure for `IsTerm`. -/
def decTerm : DecidablePred IsTerm := fun p =>
  letI : ∀ q, Decidable (Nat.Prime q) := decPrime
  by unfold IsTerm InA094383; infer_instance

end OMA.A216496H1

open OMA.A216496H1 in
theorem OMA.solution : OMA.R_oeis_a216496_R1.H1 := by
  have h1 : IsTerm 557 := @of_decide_eq_true _ (decTerm 557) (by decide +kernel)
  have h2 : @Nat.count IsTerm decTerm 557 = 24 := by decide +kernel
  show Nat.nth IsTerm (25 - 1) = 557
  rw [show 25 - 1 = 24 from rfl, ← h2]
  exact @Nat.nth_count IsTerm decTerm 557 h1
