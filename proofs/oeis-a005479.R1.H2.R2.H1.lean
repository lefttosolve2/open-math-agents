import OMAReductions.R_oeis_a005479_R1_H2_R2

-- Credit: @eltociear
-- Explicit small factors: 1087 ∣ L(32), 127 ∣ L(64), 119809 ∣ L(128), 34303 ∣ L(256), 21503 ∣ L(512).
-- L(n) is evaluated through the linear pair recursion lp n = (L n, L (n+1)) (proved equal to lucas by
-- induction) and the divisibilities are checked by decide.

namespace EltQ_oeis_a005479_R1_H2_R2

open OMA.S_oeis_a005479

def lp : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | n + 1 => ((lp n).2, (lp n).1 + (lp n).2)

theorem lp_eq : ∀ n, lp n = (lucas n, lucas (n + 1))
  | 0 => rfl
  | n + 1 => by rw [lp, lp_eq n]; simp [lucas, add_comm]

theorem comp (n f : ℕ) (hf : 2 ≤ f) (hd : f ∣ (lp n).1) (hlt : f < (lp n).1) : ¬ (lucas n).Prime := by
  rw [lp_eq] at hd hlt
  exact Nat.not_prime_of_dvd_of_lt hd hf hlt

theorem key : ∀ a : ℕ, 5 ≤ a → a ≤ 9 → ¬ (lucas (2 ^ a)).Prime := by
  intro a h1 h2
  interval_cases a
  · exact comp _ 1087 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact comp _ 127 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact comp _ 119809 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact comp _ 34303 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact comp _ 21503 (by norm_num) (by decide +kernel) (by decide +kernel)

end EltQ_oeis_a005479_R1_H2_R2

theorem OMA.solution : OMA.R_oeis_a005479_R1_H2_R2.H1 := EltQ_oeis_a005479_R1_H2_R2.key
