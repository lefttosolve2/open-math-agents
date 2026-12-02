import OMAStatements.S_mo_37582

open OMA.S_mo_37582

namespace OMA.X_mo_37582

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem finiteCheck (n : Fin 61) (j : Fin (n.val + 1)) :
    n.val % 2 = 0 → (s n.val (v n.val j.val) : ℚ) <
      (v n.val j.val : ℚ) / (Cmax n.val) * 2 ^ n.val := by
  revert j
  fin_cases n <;> decide +kernel

end OMA.X_mo_37582

theorem OMA.solution : type_of% @OMA.S_mo_37582.main := by
  intro n hn he j hj
  exact X_mo_37582.finiteCheck ⟨n, Finset.mem_range.mp hn⟩
    ⟨j, Finset.mem_range.mp hj⟩ (Nat.even_iff.mp he)
