import OMAStatements.S_mo_440747

/-!
# mo-440747: the extended Mersenne numbers below `100`

Every extended Mersenne number is positive. By induction on the derivation, every one below `100`
lies in the list: the list is closed (below `100`) under `x ↦ 2x + 1` and under products, which is a
finite check, and the factors of a product below `100` are themselves below `100`. Conversely, each
listed number has an explicit derivation (for example `9 = 3 · 3`, `19 = 2 · 9 + 1`, `49 = 7 · 7`).
-/

-- Problem: MathOverflow 440747 (extended Mersenne numbers)
-- Credit: @SulkBash

open OMA.S_mo_440747

namespace MO440747

def S : List ℕ := [1, 3, 7, 9, 15, 19, 21, 27, 31, 39, 43, 45, 49, 55, 57, 63, 79,
  81, 87, 91, 93, 99]

lemma pos {m : ℕ} (h : ExtMersenne m) : 1 ≤ m := by
  induction h with
  | one => exact le_rfl
  | succ _ _ => omega
  | mul _ _ ihx ihy => exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

lemma closed_succ : ∀ x ∈ S, 2 * x + 1 < 100 → 2 * x + 1 ∈ S := by decide

lemma closed_mul : ∀ x ∈ S, ∀ y ∈ S, x * y < 100 → x * y ∈ S := by decide

lemma sound {m : ℕ} (h : ExtMersenne m) : m < 100 → m ∈ S := by
  induction h with
  | one => intro _; decide
  | @succ x _ ih => intro hm; exact closed_succ x (ih (by omega)) hm
  | @mul x y hx hy ihx ihy =>
    intro hm
    have h1 := pos hx
    have h2 := pos hy
    have hx' : x < 100 := lt_of_le_of_lt (Nat.le_mul_of_pos_right x h2) hm
    have hy' : y < 100 := lt_of_le_of_lt (Nat.le_mul_of_pos_left y h1) hm
    exact closed_mul x (ihx hx') y (ihy hy') hm

open ExtMersenne in
lemma complete : ∀ m ∈ S, ExtMersenne m := by
  have e1 : ExtMersenne 1 := one
  have e3 : ExtMersenne 3 := succ e1
  have e7 : ExtMersenne 7 := succ e3
  have e9 : ExtMersenne 9 := mul e3 e3
  have e15 : ExtMersenne 15 := succ e7
  have e19 : ExtMersenne 19 := succ e9
  have e21 : ExtMersenne 21 := mul e3 e7
  have e27 : ExtMersenne 27 := mul e3 e9
  have e31 : ExtMersenne 31 := succ e15
  have e39 : ExtMersenne 39 := succ e19
  have e43 : ExtMersenne 43 := succ e21
  have e45 : ExtMersenne 45 := mul e3 e15
  have e49 : ExtMersenne 49 := mul e7 e7
  have e55 : ExtMersenne 55 := succ e27
  have e57 : ExtMersenne 57 := mul e3 e19
  have e63 : ExtMersenne 63 := succ e31
  have e79 : ExtMersenne 79 := succ e39
  have e81 : ExtMersenne 81 := mul e9 e9
  have e87 : ExtMersenne 87 := succ e43
  have e91 : ExtMersenne 91 := succ e45
  have e93 : ExtMersenne 93 := mul e3 e31
  have e99 : ExtMersenne 99 := succ e49
  intro m hm
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end MO440747

open MO440747 in
theorem OMA.solution : type_of% @OMA.S_mo_440747.main := by
  intro m hm
  exact ⟨fun h => sound h hm, fun h => complete m h⟩
