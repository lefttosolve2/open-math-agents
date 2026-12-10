import OMAReductions.R_oeis_a319045_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
Verifies the explicit certificate supplied by @TheBeems in reduction A319045.R1.
The conditional lower bound is due to David Wasserman (OEIS A319045, 2019).
Each fixed divisor is either a prime fifth power or a prime square times a
different prime. The remaining checks are integer division and Euclid's algorithm.
-/

private def primePairs : Fin 39 → ℕ × ℕ := ![
  (83,83), (89,89), (19,3), (37,97), (5,7), (3,13), (31,11), (23,101),
  (103,3), (107,5), (17,109), (7,3), (29,113), (127,127), (3,5),
  (131,131), (137,137), (11,3), (13,7), (139,5), (149,3), (151,19),
  (157,157), (3,3), (163,5), (167,7), (173,3), (179,17), (181,11),
  (5,3), (191,23), (193,13), (3,7), (197,197), (199,5), (211,3),
  (223,223), (227,31), (229,3)]

private theorem count_prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private theorem row_count {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : if p = q then n = p^5 else n = p^2 * q ∧ (p^2).Coprime q) :
    n.divisors.card = 6 := by
  split at h
  · rw [h, count_prime_power hp]
  · obtain ⟨rfl, hc⟩ := h
    have hqcard : q.divisors.card = 2 := by
      simpa using count_prime_power hq 1
    rw [hc.card_divisors_mul, count_prime_power hp, hqcard]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_oeis_a319045_R1.H2 := by
  unfold OMA.R_oeis_a319045_R1.H2
  intro c m d
  refine ⟨Nat.odd_iff.mpr (by decide), Nat.even_iff.mpr (by decide), by decide, ?_, ?_⟩
  · have small : ∀ k : Fin 40, k.val.Prime → k.val ∣ m := by decide
    intro p hp hle
    exact small ⟨p, by omega⟩ hp
  · have arithmetic : ∀ i : Fin 39, 0 < d i ∧ d i ∣ m ∧ d i ∣ (c + 2*i.val) ∧
        Nat.Coprime m ((c + 2*i.val) / d i) := by decide
    have factors : ∀ i : Fin 39,
        (primePairs i).1.Prime ∧ (primePairs i).2.Prime ∧
        (if (primePairs i).1 = (primePairs i).2 then d i = (primePairs i).1^5
         else d i = (primePairs i).1^2 * (primePairs i).2 ∧
              ((primePairs i).1^2).Coprime (primePairs i).2) := by decide
    intro i
    obtain ⟨hpos, hm, hc, hgcd⟩ := arithmetic i
    obtain ⟨hp, hq, hf⟩ := factors i
    exact ⟨hpos, hm, hc, hgcd, row_count hp hq hf⟩

