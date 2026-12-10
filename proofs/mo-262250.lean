import OMAStatements.S_mo_262250

/-
Take n = 4, the coordinates 4 and 7, and p = 11. The only short
integer relation is zero. Both nonzero residues cannot be at most 4,
since their sum is a positive multiple of 11.

The same obstruction works at arbitrarily large scales. With ell = 1,
any n > 1 and any prime p > 2*n in the stipulated range, choose
a = n and b = n + (p mod n). These are coprime. Writing
q = p / n gives (q-1)*a + b = p. If both residues were at most n,
their positive weighted sum would be at most q*n < p and divisible by p.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262250.main) := by
  intro h
  let a : Fin 2 → ℕ := ![4, 7]
  have half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow]
    norm_num
  have full : (4 : ℝ) ^ ((1 : ℝ) + 1 / 2) = 8 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, half]
    norm_num
  have rangeA (i : Fin 2) : 4 ≤ a i ∧ a i ≤ 2 * 4 := by
    fin_cases i <;> decide
  have independent (d : Fin 2 → ℤ)
      (rel : (∑ i, (a i : ℤ) * d i) = 0)
      (small : ∀ i, ((|d i| : ℤ) : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ)) :
      ∀ i, d i = 0 := by
    simp [Fin.sum_univ_two, a] at rel
    have bound : |d 1| ≤ 2 := by exact_mod_cast (half ▸ small 1)
    obtain ⟨lo, hi⟩ := abs_le.mp bound
    intro i
    have cases : d 1 = -2 ∨ d 1 = -1 ∨ d 1 = 0 ∨ d 1 = 1 ∨ d 1 = 2 := by omega
    have zeroes : d 0 = 0 ∧ d 1 = 0 := by
      rcases cases with h | h | h | h | h <;> constructor <;> omega
    fin_cases i
    · exact zeroes.1
    · exact zeroes.2
  obtain ⟨m, lo, hi, hm⟩ := h 2 4 a (1/2) 1 11 (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) rangeA independent (by decide)
    (by norm_num [full]) (by norm_num [full])
  norm_num [half] at lo hi
  have l : 2 < m := by exact_mod_cast lo
  have u : m < 9 := by exact_mod_cast hi
  have x := hm 0
  have y := hm 1
  simp [a] at x y
  have obstruction : ∀ j : Fin 9, 2 < j.val →
      ¬ (j.val * 4 % 11 ≤ 4 ∧ j.val * 7 % 11 ≤ 4) := by decide
  exact obstruction ⟨m,u⟩ l ⟨x,y⟩
