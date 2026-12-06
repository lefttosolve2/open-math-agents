import OMAStatements.S_mo_37582
import Mathlib

namespace OMA.S_mo_37582

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma natv : ∀ n ∈ Finset.range 61, n % 2 = 0 → ∀ j ∈ Finset.range (n + 1),
    s n (v n j) * Cmax n < v n j * 2 ^ n := by
  decide

lemma cpos (n : ℕ) : 0 < Cmax n := by
  have h1 : v n 0 = 1 := by
    unfold v; simp [Nat.div_self (Nat.factorial_pos n)]
  have : v n 0 ≤ Cmax n := Finset.le_sup (f := v n) (Finset.mem_range.mpr (Nat.succ_pos n))
  omega

theorem sol : type_of% @OMA.S_mo_37582.main := by
  intro n hn he j hj
  have h := natv n hn (Nat.even_iff.mp he) j hj
  have hc : (0:ℚ) < Cmax n := by exact_mod_cast cpos n
  rw [div_mul_eq_mul_div, lt_div_iff₀ hc]
  exact_mod_cast h

end OMA.S_mo_37582

theorem OMA.solution : type_of% @OMA.S_mo_37582.main := OMA.S_mo_37582.sol
