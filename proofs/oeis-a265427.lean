import OMAStatements.S_oeis_a265427

namespace R188
open OMA.S_oeis_a265427

def G (t : ℕ) (i : ℤ) : Bool := decide (0 ≤ i ∧ i ≤ t ∧ (i = 0 ∨ (i + t) % 4 ≠ 3))

theorem rule188 (l c r : Bool) :
    ruleOut 188 l c r = ((l && !c) || (!l && c) || (l && c && r)) := by
  cases l <;> cases c <;> cases r <;> decide

theorem step (t : ℕ) (i : ℤ) :
    ruleOut 188 (G t (i - 1)) (G t i) (G t (i + 1)) = G (t + 1) i := by
  rw [rule188]
  simp only [G]
  push_cast
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  omega

theorem cell_eq (t : ℕ) (i : ℤ) : cell 188 t i = G t i := by
  induction t generalizing i with
  | zero =>
    show decide (i = 0) = _
    simp only [G]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    push_cast
    omega
  | succ t ih =>
    show ruleOut 188 (cell 188 t (i - 1)) (cell 188 t i) (cell 188 t (i + 1)) = _
    rw [ih, ih, ih, step]

def B (n : ℕ) : ℤ :=
  ∑ d ∈ Finset.range (n + 1), if (d = n ∨ (2 * n - d) % 4 ≠ 3) then (10 : ℤ) ^ d else 0

theorem a_eq_B (n : ℕ) : a n = B n := by
  let f : ℕ → ℤ := fun d => if (d ≤ n ∧ (d = n ∨ (2 * n - d) % 4 ≠ 3)) then (10 : ℤ) ^ d else 0
  have h1 : a n = ∑ j ∈ Finset.range (2 * n + 1), f (2 * n + 1 - 1 - j) := by
    unfold a
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    rw [cell_eq]
    simp only [G, f, show 2 * n + 1 - 1 - j = 2 * n - j by omega, decide_eq_true_eq]
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [h1, Finset.sum_range_reflect f (2 * n + 1), show 2 * n + 1 = (n + 1) + n by ring,
    Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range n, f (n + 1 + x) = 0 := by
    refine Finset.sum_eq_zero (fun x _ => ?_)
    simp only [f]
    rw [if_neg (by omega)]
  rw [h2, add_zero]
  unfold B
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [Finset.mem_range] at hd
  simp only [f]
  simp [show d ≤ n by omega]

def P : ℕ → ℤ
  | 0 => 11100
  | 1 => 11010
  | 2 => 10110
  | _ => 11109

def Q (r : ℕ) : ℤ := if r % 2 = 0 then -1101 else -111

theorem B_step (m : ℕ) : B (m + 4) = B m + P (m % 4) * 10 ^ m := by
  have hC : ∀ n ≥ m, n % 4 = m % 4 → ∀ d ∈ Finset.range m,
      (if (d = n ∨ (2 * n - d) % 4 ≠ 3) then (10 : ℤ) ^ d else 0) =
      (if (2 * m - d) % 4 ≠ 3 then (10 : ℤ) ^ d else 0) := by
    intro n h1 h2 d hd
    rw [Finset.mem_range] at hd
    split_ifs <;> first | rfl | omega
  unfold B
  rw [show m + 4 + 1 = m + 1 + 1 + 1 + 1 + 1 by ring]
  simp only [Finset.sum_range_succ]
  rw [Finset.sum_congr rfl (hC _ (by omega) (by omega)), Finset.sum_congr rfl (hC m le_rfl rfl)]
  simp only [true_or, if_true]
  have h4 : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h
  all_goals
    rw [h]
    split_ifs <;> first | (exfalso; omega) | (simp only [P]; ring)

theorem B_closed : ∀ n : ℕ, 9999 * B n = P (n % 4) * 10 ^ n + Q (n % 4)
  | 0 | 1 | 2 | 3 => by decide
  | m + 4 => by
    rw [B_step, mul_add, B_closed m, show (m + 4) % 4 = m % 4 by omega]
    ring

theorem a_closed (n : ℕ) : 9999 * a n = P (n % 4) * 10 ^ n + Q (n % 4) := by
  rw [a_eq_B]; exact B_closed n

theorem recur (m : ℕ) : a (m + 6) = a (m + 4) + 10000 * a (m + 2) - 10000 * a m := by
  have h6 := a_closed (m + 6)
  have h4 := a_closed (m + 4)
  have h2 := a_closed (m + 2)
  have h0 := a_closed m
  rw [show (m + 6) % 4 = (m + 2) % 4 by omega] at h6
  rw [show (m + 4) % 4 = m % 4 by omega] at h4
  have hQ : Q ((m + 2) % 4) = Q (m % 4) := by
    simp only [Q, show (m + 2) % 4 % 2 = m % 4 % 2 by omega]
  apply mul_left_cancel₀ (show (9999 : ℤ) ≠ 0 by norm_num)
  linear_combination h6 - h4 - 10000 * h2 + 10000 * h0 + (1 - 10000) * hQ

theorem residue (b : ℤ) (n : ℕ) (hb : b ^ 4 ≡ 1 [ZMOD 9999]) :
    (11100 * b ^ n) % 9999 = (11100 * b ^ (n % 4)) % 9999 := by
  have h : b ^ (4 * (n / 4) + n % 4) ≡ b ^ (n % 4) [ZMOD 9999] := by
    rw [pow_add, pow_mul]
    simpa using (hb.pow (n / 4)).mul_right (b ^ (n % 4))
  simpa only [show 4 * (n / 4) + n % 4 = n by omega] using (h.mul_left 11100).eq

end R188

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a265427.main := by
  open OMA.S_oeis_a265427 R188 in
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rcases n with _ | _ | _ | _ | _ | _ | m <;> first | omega | exact recur m
  · have v : ∀ n, n < 6 → (a n : ℚ) = [1, 11, 101, 1111, 11101, 110111].getD n 0 := by
      intro n hn
      have h := a_closed n
      interval_cases n <;> norm_num [P, Q] at h ⊢ <;> exact_mod_cast (by omega)
    rw [show ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2) : PowerSeries ℚ)
        = 1 - X ^ 2 - C 10000 * X ^ 4 + C 10000 * X ^ 6 by simp only [map_ofNat]; ring,
      show (1 + 11 * X + 100 * X ^ 2 + 1100 * X ^ 3 + 1000 * X ^ 4 - 1000 * X ^ 5 : PowerSeries ℚ)
        = 1 + C 11 * X ^ 1 + C 100 * X ^ 2 + C 1100 * X ^ 3 + C 1000 * X ^ 4 - C 1000 * X ^ 5 by
          simp only [map_ofNat]; ring]
    rw [show ∀ p : PowerSeries ℚ, p * (1 - X ^ 2 - C 10000 * X ^ 4 + C 10000 * X ^ 6)
        = p - p * X ^ 2 - C 10000 * (p * X ^ 4) + C 10000 * (p * X ^ 6) from fun p => by ring]
    ext n
    simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
    rcases n with _ | _ | _ | _ | _ | _ | n
    iterate 6 simp [v] <;> norm_num
    have := recur n
    simp only [show n + 1 + 1 + 1 + 1 + 1 + 1 = n + 6 by ring]
    simp
    rw [this]
    push_cast
    ring
  · intro n
    have coeffs (r : ℕ) (hr : r < 4) :
        P r = 9999 + (11100 * 10 ^ r) % 9999 ∧ Q r = -((11100 * 100 ^ r) % 9999) := by
      interval_cases r <;> decide
    obtain ⟨hp, hq⟩ := coeffs (n % 4) (by omega)
    have h := a_closed n
    rw [hp, hq, ← residue 10 n (by decide), ← residue 100 n (by decide),
      Int.emod_def, Int.emod_def] at h
    have fl (b : ℤ) : ⌊11100 * (b : ℚ) ^ n / 9999⌋ = 11100 * b ^ n / 9999 := by
      simpa using Rat.floor_intCast_div_natCast (11100 * b ^ n) 9999
    simp only [zpow_natCast]
    have f := fl 100
    have g := fl 10
    simp only [Int.cast_ofNat] at f g
    rw [f, g]
    suffices a n = 11100 * 100 ^ n / 9999 + 10 ^ n - 11100 * 10 ^ n / 9999 * 10 ^ n by
      exact_mod_cast this
    have sq : (100 : ℤ) ^ n = (10 ^ n) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
    rw [sq] at h ⊢
    apply mul_left_cancel₀ (by decide : (9999 : ℤ) ≠ 0)
    linear_combination h
