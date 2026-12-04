import OMAReductions.R_oeis_a325142_R1

-- Step oeis-a325142.R1.H1: hypothesis H1 of reduction oeis-a325142.R1
-- Kernel-checked Boolean search over n up to 300 for k with n - k and n + k both prime.

namespace OMAHelp_oeis_a325142

def chk325 : Bool := (List.range 301).all fun n =>
  decide (n < 2) || (List.range (n + 1)).any fun k => decide (Nat.Prime (n - k)) && decide (Nat.Prime (n + k))

end OMAHelp_oeis_a325142

open OMAHelp_oeis_a325142 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a325142_R1.H1 := by
  show ∀ n : ℕ, n ≤ 300 → 2 ≤ n → ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime
  have hc : chk325 = true := by decide +kernel
  intro n h1 h2
  unfold chk325 at hc
  simp only [List.all_eq_true, List.mem_range] at hc
  have := hc n (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true] at this
  rcases this with h | ⟨k, -, hk1, hk2⟩
  · omega
  · exact ⟨k, hk1, hk2⟩
