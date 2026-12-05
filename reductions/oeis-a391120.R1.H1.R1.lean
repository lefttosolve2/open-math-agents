import OMAReductions.R_oeis_a391120_R1

/-! Three-digit suffixes for A391120. For 265 of the 300 residues ending in
2, 4, or 8, some power up to 11 has a 9 in its last three decimal places. -/

namespace OMA.R_oeis_a391120_R1_H1_R1

/-- Certificate over the last three digits. The position is counted from the units digit. -/
def H1 : Prop :=
  ∀ r : Fin 1000, r.val % 10 ∈ ([2, 4, 8] : List ℕ) →
    r.val ∉ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468, 502, 552, 568, 574, 624, 652, 678, 682, 702, 718, 752, 802, 818, 868, 874] : List ℕ) →
    ∃ k : Fin 12, ∃ i : Fin 3, (r.val ^ k.val / 10 ^ i.val) % 10 = 9

/-- The remaining suffixes may need a digit farther from the units place. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468, 502, 552, 568, 574, 624, 652, 678, 682, 702, 718, 752, 802, 818, 868, 874] : List ℕ) →
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k)

private theorem digit_mem {v i : ℕ} (h : v / 10 ^ i % 10 = 9) :
    9 ∈ Nat.digits 10 v := by
  rw [← Nat.getD_digits v i (by decide : 2 ≤ 10)] at h
  by_cases hi : i < (Nat.digits 10 v).length
  · rw [List.getD_eq_getElem _ _ hi] at h
    rw [← h]
    exact List.getElem_mem hi
  · rw [List.getD_eq_default _ _ (by omega)] at h
    omega

private theorem suffix_digit {x y i : ℕ} (h : x ≡ y [MOD 1000]) (hi : i < 3) :
    x / 10 ^ i % 10 = y / 10 ^ i % 10 := by
  interval_cases i
  · have h10 : x % 10 = y % 10 := h.of_dvd (by decide : 10 ∣ 1000)
    simpa only [pow_zero, Nat.div_one] using h10
  · have h100 : x % 100 = y % 100 := h.of_dvd (by decide : 100 ∣ 1000)
    change x / 10 % 10 = y / 10 % 10
    omega
  · change x % 1000 = y % 1000 at h
    change x / 100 % 10 = y / 100 % 10
    omega

theorem main : H1 → H2 → OMA.R_oeis_a391120_R1.H1 := by
  intro table remaining n hn ending
  by_cases excluded : n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468, 502, 552, 568, 574, 624, 652, 678, 682, 702, 718, 752, 802, 818, 868, 874] : List ℕ)
  · exact remaining n hn excluded
  · let r : Fin 1000 := ⟨n % 1000, Nat.mod_lt _ (by decide)⟩
    have same : r.val % 10 = n % 10 := Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 1000)
    obtain ⟨k, i, hk⟩ := table r (by simpa only [same] using ending) excluded
    refine ⟨k.val, by have := k.isLt; omega, digit_mem (i := i.val) ?_⟩
    have congruent : n ≡ r.val [MOD 1000] := (Nat.mod_modEq n 1000).symm
    exact (suffix_digit (congruent.pow k.val) i.isLt).trans hk

end OMA.R_oeis_a391120_R1_H1_R1
