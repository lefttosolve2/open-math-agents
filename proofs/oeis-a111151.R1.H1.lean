import OMAReductions.R_oeis_a111151_R1
import Mathlib

/-!
The set of represented numbers is built as a bit mask: start from the mask of squares and take
the union of its shifts by cubes, then fourth powers, then fifth powers. A general lemma describes
the bits of such a union of shifts. The kernel then checks that the low 300001 bits of the mask
together with the 22 listed bits fill every position, and that no listed bit is in the mask.
-/

namespace A111151Bounded

/-- The union of the shifts of `S` by `f 0, ..., f (k - 1)`. -/
private def orShift (S : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => orShift S f k ||| (S <<< f k)

private theorem testBit_orShift (S : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    ∀ k, (orShift S f k).testBit n = true ↔
      ∃ i, i < k ∧ f i ≤ n ∧ S.testBit (n - f i) = true
  | 0 => by simp [orShift]
  | k + 1 => by
    rw [orShift, Nat.testBit_lor, Bool.or_eq_true, testBit_orShift S f n k, Nat.testBit_shiftLeft]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · exact Or.inl ⟨i, h', h⟩
      · exact Or.inr h

private theorem testBit_one_iff (m : ℕ) : Nat.testBit 1 m = true ↔ m = 0 := by
  rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
  simp [eq_comm]

private def S1 : ℕ := orShift 1 (fun a => a ^ 2) 548
private def S2 : ℕ := orShift S1 (fun b => b ^ 3) 67
private def S3 : ℕ := orShift S2 (fun c => c ^ 4) 24
private def S4 : ℕ := orShift S3 (fun d => d ^ 5) 13

private def E : ℕ :=
  2 ^ 15 ||| 2 ^ 23 ||| 2 ^ 55 ||| 2 ^ 62 ||| 2 ^ 71 ||| 2 ^ 471 ||| 2 ^ 478 ||| 2 ^ 510 |||
  2 ^ 646 ||| 2 ^ 806 ||| 2 ^ 839 ||| 2 ^ 879 ||| 2 ^ 939 ||| 2 ^ 1023 ||| 2 ^ 1063 |||
  2 ^ 1287 ||| 2 ^ 2127 ||| 2 ^ 5135 ||| 2 ^ 6811 ||| 2 ^ 7499 ||| 2 ^ 9191 ||| 2 ^ 26471

private def M : ℕ := 2 ^ 300001

private theorem M_eq : M = 2 ^ 300001 := rfl

private theorem check : (S4 % M) ||| E = M - 1 ∧ S4 &&& E = 0 := by
  decide +kernel

private theorem low_bit (x m N n : ℕ) (hm : m = 2 ^ N) (hn : n < N) :
    (x % m).testBit n = x.testBit n := by
  subst hm
  rw [Nat.testBit_mod_two_pow]
  simp [hn]

private theorem full_bit (m N n : ℕ) (hm : m = 2 ^ N) (hn : n < N) :
    (m - 1).testBit n = true := by
  subst hm
  rw [Nat.testBit_two_pow_sub_one]
  simp [hn]

private theorem pow_bound {x n B : ℕ} (k : ℕ) (hk : k ≠ 0) (h : x ^ k ≤ n) (hB : n < B ^ k) :
    x < B := by
  by_contra hx
  exact absurd (lt_of_le_of_lt ((Nat.pow_le_pow_left (Nat.le_of_not_lt hx) k).trans h) hB)
    (lt_irrefl _)

private theorem bit_iff (n : ℕ) (hn : n ≤ 300000) :
    S4.testBit n = true ↔ ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  simp only [S4, S3, S2, S1, testBit_orShift, testBit_one_iff]
  constructor
  · rintro ⟨d, -, hd, c, -, hc, b, -, hb, a, -, ha, h⟩
    exact ⟨a, b, c, d, by omega⟩
  · rintro ⟨a, b, c, d, rfl⟩
    have ha : a < 548 := pow_bound 2 (by norm_num) (show a ^ 2 ≤ 300000 by omega) (by norm_num)
    have hb : b < 67 := pow_bound 3 (by norm_num) (show b ^ 3 ≤ 300000 by omega) (by norm_num)
    have hc : c < 24 := pow_bound 4 (by norm_num) (show c ^ 4 ≤ 300000 by omega) (by norm_num)
    have hd : d < 13 := pow_bound 5 (by norm_num) (show d ^ 5 ≤ 300000 by omega) (by norm_num)
    exact ⟨d, hd, by omega, c, hc, by omega, b, hb, by omega, a, ha, by omega, by omega⟩

private theorem E_iff (n : ℕ) : E.testBit n = true ↔
    n ∈ ({15, 23, 55, 62, 71, 471, 478, 510, 646, 806, 839, 879, 939, 1023, 1063, 1287, 2127, 5135,
        6811, 7499, 9191, 26471} : Set ℕ) := by
  simp only [E, Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]
  constructor <;> intro h <;> omega

end A111151Bounded

open A111151Bounded in
theorem OMA.solution : OMA.R_oeis_a111151_R1.H1 := by
  intro n hn
  rw [← bit_iff n hn, ← E_iff n]
  have h1 : ((S4 % M) ||| E).testBit n = true := by
    rw [check.1]
    exact full_bit M 300001 n M_eq (by omega)
  have h2 : (S4 &&& E).testBit n = false := by
    rw [check.2]
    exact Nat.zero_testBit n
  rw [Nat.testBit_lor, low_bit S4 M 300001 n M_eq (by omega)] at h1
  rw [Nat.testBit_land] at h2
  revert h1 h2
  cases S4.testBit n <;> cases E.testBit n <;> simp
