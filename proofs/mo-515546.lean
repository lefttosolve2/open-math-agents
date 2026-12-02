import OMAStatements.S_mo_515546
import Mathlib

namespace OMA.P515546

theorem solution_aux : ∀ n : ℕ, ∀ k ∈ Finset.Icc 2 n,
    ¬ (Nat.factorial n + k).Prime ∧ ¬ (primorial n + k).Prime := by
  intro n k hk
  rw [Finset.mem_Icc] at hk
  have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
  have hpk : k.minFac ≤ k := Nat.minFac_le (by omega)
  have hpd : k.minFac ∣ k := Nat.minFac_dvd k
  have key : ∀ N : ℕ, 0 < N → k.minFac ∣ N → ¬ (N + k).Prime := by
    intro N hN hd hpr
    rcases Nat.Prime.eq_one_or_self_of_dvd hpr k.minFac (dvd_add hd hpd) with h | h
    · exact hp.one_lt.ne' h
    · omega
  refine ⟨key _ (Nat.factorial_pos n) (Nat.dvd_factorial hp.pos (by omega)),
    key _ (primorial_pos n) ?_⟩
  unfold primorial
  apply Finset.dvd_prod_of_mem
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, hp⟩

end OMA.P515546

theorem OMA.solution : type_of% @OMA.S_mo_515546.main := by
  exact OMA.P515546.solution_aux
