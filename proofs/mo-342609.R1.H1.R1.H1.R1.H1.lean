import OMAReductions.R_mo_342609_R1_H1_R1_H1_R1
import Mathlib

/-!
Write `a = ∏ p` and `b = ∏ (p - 1)`. It suffices that `48 * a ≤ 77 * b`: then
`125 * a ≤ 77 * (a + b)`, and multiplying gives `6000 * a * a ≤ 5929 * b * (a + b)`.

The bound `48 * a ≤ 77 * b` holds for at most three distinct primes `≥ 5`:
* no prime: `48 ≤ 77`;
* one prime `x ≥ 5`: `48 * x ≤ 77 * (x - 1)`;
* two primes `x, y ≥ 5`: `25 * (x - 1) * (y - 1) ≥ 16 * x * y` and `48 * 25 ≤ 77 * 16`;
* three primes `x < y < z`: `x ≥ 5`, `y ≥ 7` (as `6` is not prime) and `z ≥ 11`
  (as `8, 9, 10` are not prime), and `(4/5) * (6/7) * (10/11) = 48/77`.
-/

namespace OMA.P_mo_342609_R1_H1_R1_H1_R1_H1

private lemma final (A B : ℕ) (h : 48 * A ≤ 77 * B) : A * A ≤ B * (A + B) := by
  have h' : 125 * A ≤ 77 * (A + B) := by omega
  have := Nat.mul_le_mul h h'
  nlinarith [this, Nat.zero_le (A * A), Nat.zero_le (A * B), Nat.zero_le (B * B)]

private lemma key (x y z : ℕ) (hx : 5 ≤ x) (hy : y.Prime) (hz : z.Prime) (hxy : x < y)
    (hyz : y < z) : 48 * (x * y * z) ≤ 77 * ((x - 1) * (y - 1) * (z - 1)) := by
  have hy7 : 7 ≤ y := by
    by_contra h
    have : y = 6 := by omega
    subst this
    norm_num at hy
  have hz11 : 11 ≤ z := by
    by_contra h
    have h8 : 8 ≤ z := by omega
    have h10 : z ≤ 10 := by omega
    interval_cases z <;> norm_num at hz
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : 4 * (a + 1) ≤ 5 * a := by omega
  have h2 : 6 * (b + 1) ≤ 7 * b := by omega
  have h3 : 10 * (c + 1) ≤ 11 * c := by omega
  have := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  nlinarith [this]

private lemma two (x y : ℕ) (hx : 5 ≤ x) (hy : 5 ≤ y) :
    48 * (x * y) ≤ 77 * ((x - 1) * (y - 1)) := by
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : 4 * (a + 1) ≤ 5 * a := by omega
  have h2 : 4 * (b + 1) ≤ 5 * b := by omega
  have := Nat.mul_le_mul h1 h2
  nlinarith [this]

private lemma bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) (hcard : s.card ≤ 3) :
    48 * (∏ p ∈ s, p) ≤ 77 * ∏ p ∈ s, (p - 1) := by
  rcases (by omega : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3) with h | h | h | h
  · rw [Finset.card_eq_zero] at h
    subst h
    simp
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    have hx := hs x (by simp)
    simp only [Finset.prod_singleton]
    omega
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    have hx := hs x (by simp)
    have hy := hs y (by simp)
    rw [Finset.prod_pair hxy, Finset.prod_pair hxy]
    exact two x y hx.2 hy.2
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h
    have hx := hs x (by simp)
    have hy := hs y (by simp)
    have hz := hs z (by simp)
    have hnot : x ∉ ({y, z} : Finset ℕ) := by simp [hxy, hxz]
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot, Finset.prod_pair hyz,
      Finset.prod_pair hyz]
    rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
      rcases lt_or_gt_of_ne hyz with h3 | h3
    all_goals first
      | omega
      | (have := key x y z hx.2 hy.1 hz.1 (by omega) (by omega); nlinarith [this])
      | (have := key x z y hx.2 hz.1 hy.1 (by omega) (by omega); nlinarith [this])
      | (have := key y x z hy.2 hx.1 hz.1 (by omega) (by omega); nlinarith [this])
      | (have := key y z x hy.2 hz.1 hx.1 (by omega) (by omega); nlinarith [this])
      | (have := key z x y hz.2 hx.1 hy.1 (by omega) (by omega); nlinarith [this])
      | (have := key z y x hz.2 hy.1 hx.1 (by omega) (by omega); nlinarith [this])

end OMA.P_mo_342609_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_342609_R1_H1_R1_H1_R1.H1 := by
  intro s hs hcard
  dsimp only
  exact OMA.P_mo_342609_R1_H1_R1_H1_R1_H1.final _ _
    (OMA.P_mo_342609_R1_H1_R1_H1_R1_H1.bound s hs hcard)
