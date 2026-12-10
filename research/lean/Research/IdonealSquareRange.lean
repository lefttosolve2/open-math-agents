import Mathlib

/-! # A finite certificate excluding idoneal square candidates p²−1 for 43 < p < 10000 -/

namespace IdonealSquare

private def pairs : List (ℕ × ℕ) := [
  (3,1), (7,2), (5,1), (7,1), (11,3), (11,5), (13,2), (13,6), (17,6),
  (17,3), (17,4), (11,1), (13,1), (19,3), (19,2), (23,10), (19,7), (23,4),
  (47,9), (23,9), (23,11), (17,1), (29,8), (41,16), (47,18), (41,13),
  (29,9), (31,4), (37,11), (53,20), (23,1), (29,6), (31,1), (31,2),
  (31,5), (31,7)]

private theorem pairs_ok : ∀ t ∈ pairs, t.1.Prime ∧ 0 < t.2 ∧ 2 * t.2 < t.1 := by
  decide +kernel

private theorem cover : ∀ i j : Fin 100, let p := 100 * i.val + j.val
    43 < p → p % 2 = 1 → p ^ 2 % 9 ≠ 1 → p ^ 2 % 16 ≠ 1 →
    ∃ t ∈ pairs, t.1 < p ∧ (p ^ 2 - 1 + t.2 ^ 2) % t.1 = 0 := by
  decide +kernel

theorem surviving_square_base_ge_10000 {p : ℕ} (hp : p.Prime) (hbig : 43 < p)
    (h9 : p ^ 2 % 9 ≠ 1) (h16 : p ^ 2 % 16 ≠ 1)
    (hlocal : ∀ q a : ℕ, q.Prime → q < p → 0 < a → 2 * a < q → ¬ q ∣ p ^ 2 - 1 + a ^ 2) :
    10000 ≤ p := by
  by_contra! h
  have hc := cover ⟨p / 100, by omega⟩ ⟨p % 100, by omega⟩
  dsimp only at hc
  rw [Nat.div_add_mod] at hc
  obtain ⟨⟨q, a⟩, ht, hq, hr⟩ := hc hbig (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) h9 h16
  obtain ⟨hqprime, ha, haq⟩ := pairs_ok _ ht
  exact hlocal q a hqprime hq ha haq (Nat.dvd_of_mod_eq_zero hr)

end IdonealSquare

#print axioms IdonealSquare.surviving_square_base_ge_10000
