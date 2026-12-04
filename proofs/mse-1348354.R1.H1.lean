import OMAReductions.R_mse_1348354_R1

-- Step mse-1348354.R1.H1: hypothesis H1 of reduction mse-1348354.R1
-- For n <= 150 (n not 4,5,7) n!+1 lies strictly between consecutive squares, checked by kernel computation with a fuelled Newton square root.

namespace OMAHelp_a2sq
def bitlen : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, x => if x = 0 then 0 else bitlen f (x / 2) + 1
def newton : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | f+1, x, g => if (g + x / g) / 2 < g then newton f x ((g + x / g) / 2) else g
def isqrt (x : ℕ) : ℕ := newton 400 x (2 ^ (bitlen 20000 x / 2 + 1))

lemma not_sq {x r m : ℕ} (h1 : r * r < x) (h2 : x < (r+1)*(r+1)) (h : x = m ^ 2) : False := by
  subst h
  have a : r < m := by nlinarith
  have b : m < r + 1 := by nlinarith
  omega
end OMAHelp_a2sq

open OMAHelp_a2sq in
theorem OMA.solution : OMA.R_mse_1348354_R1.H1 := by
  show ∀ n m : ℕ, n ≤ 150 → n.factorial + 1 = m ^ 2 → n = 4 ∨ n = 5 ∨ n = 7
  have key : ∀ n < 151, n ≠ 4 → n ≠ 5 → n ≠ 7 →
      isqrt (n.factorial + 1) * isqrt (n.factorial + 1) < n.factorial + 1 ∧
      n.factorial + 1 < (isqrt (n.factorial + 1) + 1) * (isqrt (n.factorial + 1) + 1) := by
    decide +kernel
  intro n m hn h
  by_contra hc
  push Not at hc
  obtain ⟨a, b, c⟩ := hc
  obtain ⟨h1, h2⟩ := key n (by omega) a b c
  exact not_sq h1 h2 h

