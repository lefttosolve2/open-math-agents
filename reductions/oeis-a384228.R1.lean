import OMAStatements.S_oeis_a384228

-- Reduction oeis-a384228.R1 of A384228: Numbers k such that 128 * 3^k - 1 is prime.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a384228_R1

open OMA.S_oeis_a384228

private theorem nonprime_of_proper_dvd {d n : ℕ} (hd : 2 ≤ d) (hn : d < n)
    (h : d ∣ n) : ¬ n.Prime := by
  intro hp
  exact (ne_of_lt hn) ((Nat.dvd_prime_two_le hp hd).mp h)

private theorem periodic (p period k : ℕ) (h : 3 ^ period ≡ 1 [MOD p]) :
    128 * 3 ^ k ≡ 128 * 3 ^ (k % period) [MOD p] := by
  have hq := h.pow (k / period)
  rw [← pow_mul, one_pow] at hq
  have hr := (Nat.ModEq.refl (3 ^ (k % period))).mul hq
  rw [← pow_add, Nat.mod_add_div, mul_one] at hr
  exact (Nat.ModEq.refl 128).mul hr

private theorem minus_dvd_of_modEq {p n : ℕ} (hn : 1 ≤ n) (h : n ≡ 1 [MOD p]) :
    p ∣ n - 1 := by
  simpa using Nat.modEq_zero_iff_dvd.mp (h.sub hn (le_refl 1) (Nat.ModEq.refl 1))

private theorem plus_dvd_of_modEq {p n : ℕ} (hp : 1 ≤ p) (h : n ≡ p - 1 [MOD p]) :
    p ∣ n + 1 := by
  have hh := h.add_right 1
  rw [Nat.sub_add_cancel hp] at hh
  exact Nat.modEq_zero_iff_dvd.mp (hh.trans Nat.modulus_modEq_zero)

private theorem center_lower_bound (k : ℕ) : 128 ≤ 128 * 3 ^ k := by
  have h : 0 < 3 ^ k := pow_pos (by decide) _
  omega

private theorem wheel_period {p : ℕ} (hp : p ∈ ([5, 7, 11, 31] : List ℕ)) :
    2 ≤ p ∧ p ≤ 31 ∧ 3 ^ 60 ≡ 1 [MOD p] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> decide

private theorem sieve_table (r : Fin 60) :
    r.val ∈ ([0, 8, 20, 24, 32, 44, 48] : List ℕ) ∨
    r.val ∈ ([2, 14, 18, 30, 38, 50, 54] : List ℕ) ∨
    ([5, 7, 11, 31] : List ℕ).any (fun p =>
      128 * 3 ^ r.val % p == 1 || 128 * 3 ^ r.val % p == p - 1) = true := by
  revert r
  decide

private theorem survives (k : ℕ) (hm : InA384228 k) (hp : InA388408 k) :
    k % 60 ∈ ([0, 8, 20, 24, 32, 44, 48] : List ℕ) ∨
    k % 60 ∈ ([2, 14, 18, 30, 38, 50, 54] : List ℕ) := by
  obtain h | h | h := sieve_table ⟨k % 60, Nat.mod_lt _ (by decide)⟩
  · exact Or.inl h
  · exact Or.inr h
  · rw [List.any_eq_true] at h
    obtain ⟨p, hmem, hx⟩ := h
    obtain ⟨hp2, hp31, hp60⟩ := wheel_period hmem
    have hk := center_lower_bound k
    have he := periodic p 60 k hp60
    simp only [Bool.or_eq_true, beq_iff_eq] at hx
    exfalso
    rcases hx with hx | hx
    · have hh : 128 * 3 ^ (k % 60) ≡ 1 [MOD p] := by
        change 128 * 3 ^ (k % 60) % p = 1 % p
        rw [hx, Nat.mod_eq_of_lt (by omega : 1 < p)]
      exact nonprime_of_proper_dvd hp2 (by omega) (minus_dvd_of_modEq (by omega) (he.trans hh)) hm
    · have hh : 128 * 3 ^ (k % 60) ≡ p - 1 [MOD p] := by
        change 128 * 3 ^ (k % 60) % p = (p - 1) % p
        rw [hx, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
      exact nonprime_of_proper_dvd hp2 (by omega) (plus_dvd_of_modEq (by omega) (he.trans hh)) hp

private theorem seventh_power_plus_not_prime (x : ℕ) (hx : 2 ≤ x) : ¬ (x ^ 7 + 1).Prime := by
  have hd : x + 1 ∣ x ^ 7 + 1 := by
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ x by omega)
    refine ⟨y * ((1 + y) ^ 5 + (1 + y) ^ 3 + (1 + y)) + 1, ?_⟩
    ring
  have hlt : x < x ^ 7 := by
    simpa only [pow_one] using (Nat.pow_lt_pow_right (by omega : 1 < x) (by decide : 1 < 7))
  exact nonprime_of_proper_dvd (by omega) (by omega) hd

private theorem no_seven_dvd (k : ℕ) (hp : InA388408 k) : k % 7 ≠ 0 := by
  intro h
  have hd := Nat.mod_add_div k 7
  rw [h, zero_add] at hd
  have he : 128 * 3 ^ k = (2 * 3 ^ (k / 7)) ^ 7 := by
    conv_lhs => rw [← hd, Nat.mul_comm 7 (k / 7), pow_mul]
    rw [mul_pow]
    norm_num
  change (128 * 3 ^ k + 1).Prime at hp
  rw [he] at hp
  have h3 : 0 < (3 : ℕ) ^ (k / 7) := by positivity
  exact seventh_power_plus_not_prime _ (by omega) hp

set_option maxRecDepth 4096 in
private theorem period_1151 : 3 ^ 575 ≡ 1 [MOD 1151] := by
  have h : 3 ^ 25 ≡ 655 [MOD 1151] := by decide
  calc
    3 ^ 575 = 3 ^ (25 * 23) := congrArg (fun e : ℕ => 3 ^ e) (by decide)
    _ = (3 ^ 25) ^ 23 := pow_mul 3 25 23
    _ ≡ 655 ^ 23 [MOD 1151] := h.pow 23
    _ ≡ 1 [MOD 1151] := by decide

set_option maxRecDepth 4096 in
private theorem period_1153 : 3 ^ 576 ≡ 1 [MOD 1153] := by
  have h : 3 ^ 24 ≡ 393 [MOD 1153] := by decide
  calc
    3 ^ 576 = 3 ^ (24 * 24) := congrArg (fun e : ℕ => 3 ^ e) (by decide)
    _ = (3 ^ 24) ^ 24 := pow_mul 3 24 24
    _ ≡ 393 ^ 24 [MOD 1153] := h.pow 24
    _ ≡ 1 [MOD 1153] := by decide

private theorem no_original_divisors {k : ℕ} (hk : 2 < k)
    (hm : InA384228 k) (hp : InA388408 k) : k % 575 ≠ 2 ∧ k % 576 ≠ 2 := by
  have hbound : 128 * 3 ^ 3 ≤ 128 * 3 ^ k :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)
  constructor
  · intro he
    have hd := periodic 1151 575 k period_1151
    rw [he] at hd
    have h1 : 128 * 3 ^ k ≡ 1 [MOD 1151] := hd.trans (by decide)
    exact nonprime_of_proper_dvd (by decide) (by norm_num at hbound; omega)
      (minus_dvd_of_modEq (by norm_num at hbound; omega) h1) hm
  · intro he
    have hd := periodic 1153 576 k period_1153
    rw [he] at hd
    have h1 : 128 * 3 ^ k ≡ 1153 - 1 [MOD 1153] := hd.trans (by decide)
    exact nonprime_of_proper_dvd (by decide) (by norm_num at hbound; omega)
      (plus_dvd_of_modEq (by decide) h1) hp

/-- The remaining exponents that are zero modulo four. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 < k → k % 60 ∈ ([0, 8, 20, 24, 32, 44, 48] : List ℕ) →
    k % 7 ≠ 0 → k % 575 ≠ 2 → k % 576 ≠ 2 →
    (128 * 3 ^ k - 1).Prime → ¬ (128 * 3 ^ k + 1).Prime

/-- The remaining exponents that are two modulo four. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 < k → k % 60 ∈ ([2, 14, 18, 30, 38, 50, 54] : List ℕ) →
    k % 7 ≠ 0 → k % 575 ≠ 2 → k % 576 ≠ 2 →
    (128 * 3 ^ k - 1).Prime → ¬ (128 * 3 ^ k + 1).Prime

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a384228.main := by
  intro h1 h2 k
  constructor
  · rintro ⟨hm, hp⟩
    by_contra he
    have hk : 2 < k := by
      by_contra! hk
      interval_cases k
      · exact no_seven_dvd 0 hp (by decide)
      · exact (show ¬ Nat.Prime 385 by decide) hp
      · exact he rfl
    obtain ⟨h575, h576⟩ := no_original_divisors hk hm hp
    rcases survives k hm hp with hs | hs
    · exact h1 k hk hs (no_seven_dvd k hp) h575 h576 hm hp
    · exact h2 k hk hs (no_seven_dvd k hp) h575 h576 hm hp
  · rintro rfl
    change Nat.Prime 1151 ∧ Nat.Prime 1153
    decide

theorem converse : (type_of% @OMA.S_oeis_a384228.main) → H1 ∧ H2 := by
  intro h
  constructor <;> intro k hk _ _ _ _ hm hp <;> exact (ne_of_gt hk) ((h k).mp ⟨hm, hp⟩)

end OMA.R_oeis_a384228_R1
