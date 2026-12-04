import OMAReductions.R_oeis_a306460_R1

-- Based on the definitions in oeis-a306460 and its merged reduction R1 (Apache-2.0).
open OMA.S_oeis_a306460

-- Translate a set of bit positions by each of f 0, ..., f (k - 1), and take the union.
private def shifts (bits : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => shifts bits f k ||| (bits <<< f k)

private theorem shifts_sound (bits : ℕ) (f : ℕ → ℕ) (k n : ℕ)
    (h : (shifts bits f k).testBit n = true) :
    ∃ i j, bits.testBit j = true ∧ j + f i = n := by
  induction k with
  | zero => simp [shifts] at h
  | succ k ih =>
    simp only [shifts, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle, h⟩
    · exact ih h
    · exact ⟨k, n - f k, h, by omega⟩

private def hexagonal (i : ℕ) := (i + 1) * (2 * (i + 1) - 1)
private def triangular (y : ℕ) := y * (y + 1) / 2
private def tetrahedral (z : ℕ) := z * (z + 1) * (z + 2) / 6

private def hexBits := shifts 1 hexagonal 65
private def pairBits := shifts hexBits triangular 46
private def sumBits := shifts pairBits tetrahedral 38

set_option maxRecDepth 4096 in
private theorem covered : ((sumBits ||| 1) % 2^10001) = 2^10001 - 1 := by decide +kernel

private theorem finite_triples (n : ℕ) :
    {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
  let b := 6 * n + 6
  apply ((Set.finite_Iic b).prod ((Set.finite_Iic b).prod (Set.finite_Iic b))).subset
  rintro ⟨x, y, z⟩ ⟨hx, he⟩
  change x ≤ b ∧ y ≤ b ∧ z ≤ b
  change x * (2 * x - 1) + y * (y + 1) / 2 + z * (z + 1) * (z + 2) / 6 = n at he
  have h₁ : x ≤ x * (2 * x - 1) := Nat.le_mul_of_pos_right x (by omega)
  have h₂ : y ≤ y * (y + 1) := Nat.le_mul_of_pos_right y (by omega)
  have h₃ : z ≤ z * (z + 1) * (z + 2) :=
    (Nat.le_mul_of_pos_right z (by omega : 0 < z + 1)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  dsimp [b]
  omega

theorem OMA.solution : OMA.R_oeis_a306460_R1.H1 := by
  intro n hn hbound
  have h := congrArg (fun bits : ℕ ↦ bits.testBit n) covered
  have hlt : n < 10001 := by omega
  have hzero : (1 : ℕ).testBit n = false := by
    exact Bool.eq_false_iff.mpr (fun he ↦
      (Nat.ne_of_gt hn) (Nat.testBit_one_eq_true_iff_self_eq_zero.mp he))
  change (((sumBits ||| 1) % 2^10001).testBit n) = (2^10001 - 1 : ℕ).testBit n at h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_or,
    hzero, hlt, decide_true, Bool.true_and, Bool.or_false] at h
  obtain ⟨z, p, hp, hz⟩ := shifts_sound pairBits tetrahedral 38 n h
  obtain ⟨y, q, hq, hy⟩ := shifts_sound hexBits triangular 46 p hp
  obtain ⟨i, j, hj, hi⟩ := shifts_sound 1 hexagonal 65 q hq
  have hj' := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hj
  apply (Set.ncard_pos (finite_triples n)).2
  exact ⟨(i + 1, y, z), Nat.succ_pos _, by
    change hexagonal i + triangular y + tetrahedral z = n
    omega⟩
