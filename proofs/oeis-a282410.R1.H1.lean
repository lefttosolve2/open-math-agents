import OMAReductions.R_oeis_a282410_R1
import Mathlib

/-!
# oeis-a282410.R1.H1: no p <= 1000 has C(2p-1, p-1) = 1 mod p^5

The binomial is rewritten as a descending factorial over a factorial
(`Nat.choose_eq_descFactorial_div_factorial`), which the kernel evaluates directly for every
2 <= p <= 1000 (primality is not even needed).
-/

namespace A282410F

def ok (p : ℕ) : Bool :=
  (2 * p - 1).descFactorial (p - 1) / (p - 1).factorial % p ^ 5 != 1

lemma chunk1 : ∀ p, p < 334 → 2 ≤ p → ok p = true := by decide +kernel
lemma chunk2 : ∀ p, p < 334 → ok (p + 334) = true := by decide +kernel
lemma chunk3 : ∀ p, p < 333 → ok (p + 668) = true := by decide +kernel

lemma ok_all (p : ℕ) (h2 : 2 ≤ p) (h : p ≤ 1000) : ok p = true := by
  rcases Nat.lt_or_ge p 334 with a | a
  · exact chunk1 p a h2
  rcases Nat.lt_or_ge p 668 with b | b
  · have := chunk2 (p - 334) (by omega); rwa [Nat.sub_add_cancel a] at this
  · have := chunk3 (p - 668) (by omega); rwa [Nat.sub_add_cancel b] at this

end A282410F

open A282410F in
theorem OMA.solution : OMA.R_oeis_a282410_R1.H1 := by
  intro p hp hle
  have h := ok_all p hp.two_le hle
  rw [ok, Nat.choose_eq_descFactorial_div_factorial] at *
  simpa using h
