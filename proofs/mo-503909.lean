import OMAStatements.S_mo_503909

/-!
For `m ≥ 1`: `10^(m+1) - 2 = 2 × 4 9⋯9`, `10^(m+1) - 1 = 9 × 1⋯1` and `10^(m+1) = 2 × 5 0⋯0`
(the families from the comments on the MathOverflow thread). The digit lists are written with
`Nat.ofDigits` and read back with `Nat.digits_ofDigits`.
-/

namespace OMA.P_mo_503909

open OMA.S_mo_503909

theorem of9 (m : ℕ) : Nat.ofDigits 10 (List.replicate m 9) + 1 = 10 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

theorem of1 (m : ℕ) : 9 * Nat.ofDigits 10 (List.replicate m 1) + 1 = 10 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

theorem of0 (m : ℕ) : Nat.ofDigits 10 (List.replicate m 0) = 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih]

theorem key : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Cute n ∧ Cute (n + 1) ∧ Cute (n + 2) := by
  intro N
  set m := N + 1 with hm
  set P := 10 ^ m with hP
  have hPm : m < P := Nat.lt_pow_self (by norm_num)
  set L1 := List.replicate m 9 ++ [4] with hL1
  set L2 := List.replicate (m + 1) 1 with hL2
  set L3 := List.replicate m 0 ++ [5] with hL3
  have e1 : Nat.ofDigits 10 L1 = Nat.ofDigits 10 (List.replicate m 9) + P * 4 := by
    rw [hL1, Nat.ofDigits_append]; simp [hP]
  have e3 : Nat.ofDigits 10 L3 = P * 5 := by
    rw [hL3, Nat.ofDigits_append, of0]; try simp [hP]
  have h9 := of9 m
  have h1 : 9 * Nat.ofDigits 10 L2 + 1 = P * 10 := by rw [hL2, of1, pow_succ]
  have d1 : Nat.digits 10 (Nat.ofDigits 10 L1) = L1 := by
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro l hl; simp [hL1, List.mem_replicate] at hl; omega
    · intro h; simp [hL1]
  have d2 : Nat.digits 10 (Nat.ofDigits 10 L2) = L2 := by
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro l hl; simp [hL2, List.mem_replicate] at hl; omega
    · intro h; simp [hL2]
  have d3 : Nat.digits 10 (Nat.ofDigits 10 L3) = L3 := by
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro l hl; simp [hL3, List.mem_replicate] at hl; omega
    · intro h; simp [hL3]
  refine ⟨2 * Nat.ofDigits 10 L1, ?_, ?_, ?_, ?_⟩
  · omega
  · refine ⟨Nat.ofDigits 10 L1, 2, by omega, by norm_num, by ring, ?_⟩
    rw [d1]
    intro d hd
    simp [hL1, List.mem_replicate] at hd
    norm_num
    omega
  · refine ⟨Nat.ofDigits 10 L2, 9, by omega, by norm_num, by omega, ?_⟩
    rw [d2]
    intro d hd
    simp [hL2, List.mem_replicate] at hd
    norm_num
    omega
  · refine ⟨Nat.ofDigits 10 L3, 2, by omega, by norm_num, by omega, ?_⟩
    rw [d3]
    intro d hd
    simp [hL3, List.mem_replicate] at hd
    norm_num
    omega

end OMA.P_mo_503909

theorem OMA.solution : type_of% @OMA.S_mo_503909.main := OMA.P_mo_503909.key
