import OMAReductions.R_oeis_a391205_R1_H1_R1

namespace DigitBlocks

open OMA.R_oeis_a391205_R1 (mem7)

private theorem expansion (b t k : ℕ) : ∃ tail : ℕ,
    (1 + b * t) ^ k = 1 + b * (k * t + b * (k.choose 2 * t ^ 2 +
      b * (k.choose 3 * t ^ 3 + b * tail))) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨tail, ht⟩ := ih
    refine ⟨tail * (1 + b * t) + k.choose 3 * t ^ 4, ?_⟩
    rw [pow_succ, ht]
    simp only [Nat.choose_succ_succ' k 2,
      Nat.choose_succ_succ' k 1, Nat.choose_one_right]
    ring

private theorem div_block {b a c : ℕ} (ha : a < b) :
    (a + b * c) / b = c := by
  rw [Nat.add_mul_div_left _ _ (Nat.zero_le a |>.trans_lt ha), Nat.div_eq_of_lt ha, zero_add]

private def hasSeven (n : ℕ) : Bool :=
  decide (n % 10 = 7 ∨ n / 10 % 10 = 7)

private theorem lowDigits {x y : ℕ} (h : x % 100 = y % 100) :
    hasSeven x = hasSeven y := by
  have hu : x % 10 = y % 10 := by
    rw [← Nat.mod_mod_of_dvd x (show 10 ∣ 100 by decide),
      ← Nat.mod_mod_of_dvd y (show 10 ∣ 100 by decide), h]
  have ht : x / 10 % 10 = y / 10 % 10 := by
    rw [← Nat.mod_mul_right_div_self x 10 10, ← Nat.mod_mul_right_div_self y 10 10]
    exact congrArg (· / 10) h
  simp only [hasSeven, hu, ht]

private theorem noSevenBlock {n d c b r : ℕ}
    (hdiv : n / 10 ^ d = c + b * r) (hb : 100 ∣ b) (hn : 7 ∉ Nat.digits 10 n) :
    hasSeven c ≠ true := by
  have heq : hasSeven (n / 10 ^ d) = hasSeven c := by
    apply lowDigits
    obtain ⟨m, rfl⟩ := hb
    rw [hdiv, mul_assoc, Nat.add_mul_mod_self_left]
  intro hs
  have hd : hasSeven (n / 10 ^ d) = true := heq.trans hs
  simp only [hasSeven, decide_eq_true_eq] at hd
  apply hn
  rcases hd with hd | hd
  · exact mem7 d n hd
  · rw [Nat.div_div_eq_div_mul, ← pow_succ] at hd
    exact mem7 (d + 1) n hd

private def survivors : List ℕ := [2, 4, 28, 32, 65, 66]

set_option maxRecDepth 4000 in
private theorem firstBlockCheck : (List.range 100).all (fun r =>
    decide (r % 10 = 0 ∨ r ∈ survivors) ||
      (List.range 15).any (fun k => hasSeven (k * r))) = true := by decide

private theorem nextBlocksCheck : survivors.all (fun r =>
    (List.range 14).any (fun k =>
      hasSeven (k.choose 2 * r ^ 2) || hasSeven (k.choose 3 * r ^ 3))) = true := by decide

private theorem bound : ∀ t j : ℕ, 2 ≤ j → t % 10 ≠ 0 →
    (∀ k : ℕ, k ≤ 14 → 7 ∉ Nat.digits 10 ((1 + 10 ^ j * t) ^ k)) →
    t % 100 ∈ ({2, 4, 28, 32, 65, 66} : Finset ℕ) ∧ 10 ^ j ≤ 78 * t ^ 2 := by
  intro t j hj ht hn
  let b := 10 ^ j
  have hb : 1 < b := one_lt_pow₀ (by decide) (by omega)
  have hb100 : 100 ∣ b := Nat.pow_dvd_pow 10 hj
  have hm : t ≡ t % 100 [MOD 100] := (Nat.mod_mod t 100).symm
  have first (k : ℕ) (hk : k ≤ 14) : hasSeven (k * t) ≠ true := by
    obtain ⟨tail, h⟩ := expansion b t k
    refine noSevenBlock (d := j) (r := k.choose 2 * t ^ 2 +
      b * (k.choose 3 * t ^ 3 + b * tail)) ?_ hb100 (hn k hk)
    change (1 + b * t) ^ k / b = _
    rw [h, div_block hb]
  have hcase := List.all_eq_true.mp firstBlockCheck (t % 100)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hcase
  have hrs : t % 100 ∈ survivors := by
    rcases hcase with (hz | hs) | ⟨k, hk, hs⟩
    · exact (ht ((Nat.mod_mod_of_dvd t (show 10 ∣ 100 by decide)).symm.trans hz)).elim
    · exact hs
    · exact (first k (by omega) ((lowDigits ((Nat.ModEq.refl k).mul hm)).trans hs)).elim
  refine ⟨?_, ?_⟩
  · simpa [survivors] using hrs
  change b ≤ 78 * t ^ 2
  by_contra! hgap
  have htpos : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; exact ht rfl)
  have hcheck := List.all_eq_true.mp nextBlocksCheck (t % 100) hrs
  simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true] at hcheck
  obtain ⟨k, hk, hseven⟩ := hcheck
  have hkt : k * t < b := calc
    k * t ≤ 78 * t ^ 2 := by
      rw [pow_two]
      exact (Nat.mul_le_mul_right t (show k ≤ 78 by omega)).trans
        (Nat.mul_le_mul_left 78 (by simpa using Nat.mul_le_mul_right t htpos : t ≤ t * t))
    _ < b := hgap
  have hk' : k.choose 2 * t ^ 2 < b :=
    (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (show k ≤ 13 by omega))).trans_lt hgap
  obtain ⟨tail, hexpand⟩ := expansion b t k
  have hsec : (1 + 10 ^ j * t) ^ k / 10 ^ (j * 2) =
      k.choose 2 * t ^ 2 + b * (k.choose 3 * t ^ 3 + b * tail) := by
    rw [pow_mul, pow_two, ← Nat.div_div_eq_div_mul]
    change (1 + b * t) ^ k / b / b = _
    rw [hexpand, div_block hb, div_block hkt]
  rcases hseven with hk2 | hk3
  · exact noSevenBlock hsec hb100 (hn k (by omega))
      ((lowDigits ((Nat.ModEq.refl (k.choose 2)).mul (hm.pow 2))).trans hk2)
  · have hthird : (1 + 10 ^ j * t) ^ k / 10 ^ (j * 3) =
        k.choose 3 * t ^ 3 + b * tail := by
      rw [show j * 3 = j * 2 + j by omega, pow_add, ← Nat.div_div_eq_div_mul, hsec]
      exact div_block hk'
    exact noSevenBlock hthird hb100 (hn k (by omega))
      ((lowDigits ((Nat.ModEq.refl (k.choose 3)).mul (hm.pow 3))).trans hk3)

end DigitBlocks

theorem OMA.solution : OMA.R_oeis_a391205_R1_H1_R1.H1 :=
  DigitBlocks.bound
