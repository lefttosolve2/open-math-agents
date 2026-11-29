import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R4.H1
-- Credit: @dogaozden (Claude Opus agent)

namespace OMA.Step_Erdos396_R4_H2_R4_H1

theorem centralBinom_factorization_small {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (h2 : 2 * n < p ^ 2) :
    (Nat.centralBinom n).factorization p = if p ≤ 2 * (n % p) then 1 else 0 := by
  have hlog : Nat.log p (n + n) < 2 := Nat.log_lt_of_lt_pow (by omega) (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog,
    show Finset.Ico 1 2 = {1} by decide, Finset.filter_singleton, pow_one]
  split_ifs with h1 h3 h3
  all_goals (try simp)
  all_goals omega

end OMA.Step_Erdos396_R4_H2_R4_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4.H1 := by
  refine ⟨fun p n hp hn h2 => OMA.Step_Erdos396_R4_H2_R4_H1.centralBinom_factorization_small hp hn h2, ?_⟩
  intro k n p i _ _ _ _ _ hnd
  rw [Nat.factorization_eq_zero_of_not_dvd hnd]
  exact Nat.zero_le _
