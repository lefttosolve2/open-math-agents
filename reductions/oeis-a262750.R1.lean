import OMAStatements.S_oeis_a262750

-- Reduce the square bound to prime-factor tests and lift even witnesses by powers of four.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a262750_R1

/-- Away from multiples of four, find a small totient with a two-square complement.
For odd `z` the complement must also admit a representation with at least one even square. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ¬ 4 ∣ n → n ≠ 3 → n ≠ 13 →
  ∃ z : ℕ, 0 < z ∧ z ^ 2 ≤ n ∧
    let r := n - Nat.totient (z ^ 2)
    (Even z ∨ r % 4 ≠ 2) ∧ ∀ p ∈ r.primeFactors, p % 4 = 3 → Even (padicValNat p r)

/-- At positive multiples of four that are not multiples of sixteen, seek an even witness.
The inputs eight and fifty-six are treated separately. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → 4 ∣ n → ¬ 16 ∣ n → n ≠ 8 → n ≠ 56 →
  ∃ z : ℕ, 0 < z ∧ z ^ 2 ≤ n ∧ Even z ∧
    let r := n - Nat.totient (z ^ 2)
    ∀ p ∈ r.primeFactors, p % 4 = 3 → Even (padicValNat p r)

open OMA.S_oeis_a262750

private theorem square_mod_four_of_odd {x : ℕ} (hx : Odd x) : x ^ 2 % 4 = 1 := by
  have hpar : x % 2 = 1 := Nat.odd_iff.mp hx
  have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
  rw [Nat.pow_mod, Nat.pow_mod]
  rcases hx4 with h | h <;> simp [h]

private theorem cast_complement {n z x y : ℕ} (hz : z ^ 2 ≤ n)
    (h : n - Nat.totient (z ^ 2) = x ^ 2 + y ^ 2) :
    (n : ℤ) - (Nat.totient (z ^ 2) : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by
  have hφ : Nat.totient (z ^ 2) ≤ n := (Nat.totient_le _).trans hz
  exact_mod_cast h

private theorem bound_of_witness {n z : ℕ} {x y : ℤ} (hz : 0 < z) (hzsq : z ^ 2 ≤ n)
    (hxy : (n : ℤ) - (Nat.totient (z ^ 2) : ℤ) = x ^ 2 + y ^ 2)
    (hpar : Even (x * y * (z : ℤ))) : a n ^ 2 ≤ n := by
  have hle : a n ≤ z := Nat.sInf_le (s := {w : ℕ | 0 < w ∧
      (∃ x y : ℤ, (n : ℤ) - (Nat.totient (w ^ 2) : ℤ) = x ^ 2 + y ^ 2 ∧
        Even (x * y * (w : ℤ))) ∧
      ∀ k : ℕ, 0 < k → k < w → Nat.totient (k ^ 2) < n})
    ⟨hz, ⟨x, y, hxy, hpar⟩, fun k _ hk =>
      (Nat.totient_le _).trans_lt ((Nat.pow_lt_pow_left hk (by decide : 2 ≠ 0)).trans_le hzsq)⟩
  exact (Nat.pow_le_pow_left hle 2).trans hzsq

private theorem bound_of_factor_test (h1 : H1) {n : ℕ} (hn : 0 < n) (h4 : ¬ 4 ∣ n)
    (h3 : n ≠ 3) (h13 : n ≠ 13) : a n ^ 2 ≤ n := by
  obtain ⟨z, hz, hzsq, hpar, hp⟩ := h1 n hn h4 h3 h13
  obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.mpr hp
  refine bound_of_witness hz hzsq (cast_complement hzsq hxy) ?_
  rcases hpar with hzEven | hr
  · exact (Even.mul_left hzEven _ : Even (x * y * z)).natCast
  rcases Nat.even_or_odd x with hx | hx
  · exact ((hx.mul_right y).mul_right z).natCast
  rcases Nat.even_or_odd y with hy | hy
  · exact ((hy.mul_left x).mul_right z).natCast
  exfalso
  apply hr
  rw [hxy]
  calc
    (x ^ 2 + y ^ 2) % 4 = (x ^ 2 % 4 + y ^ 2 % 4) % 4 := Nat.add_mod ..
    _ = 2 := by rw [square_mod_four_of_odd hx, square_mod_four_of_odd hy]

private theorem even_witness (h2 : H2) (n : ℕ) (hn : 0 < n) (h4 : 4 ∣ n)
    (h8 : n ≠ 8) (h32 : n ≠ 32) (h56 : n ≠ 56) :
    ∃ z x y : ℕ, 0 < z ∧ Even z ∧ z ^ 2 ≤ n ∧
      n - Nat.totient (z ^ 2) = x ^ 2 + y ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h16 : 16 ∣ n
    · obtain ⟨k, hk⟩ := h16
      by_cases he128 : n = 128
      · rw [he128]
        exact ⟨6, 4, 10, by decide, by decide, by decide, by decide⟩
      by_cases he224 : n = 224
      · rw [he224]
        exact ⟨6, 4, 14, by decide, by decide, by decide, by decide⟩
      have hmul : n = 4 * (4 * k) := by omega
      obtain ⟨z, x, y, hz, hze, hzsq, hxy⟩ := ih (4 * k) (by omega)
        (by omega) (dvd_mul_right 4 k) (by omega) (by omega) (by omega)
      have hz2 : Even (z ^ 2) := by simpa [pow_two] using hze.mul_right z
      have hz4 : Even (2 * z ^ 2) := ⟨z ^ 2, by omega⟩
      have hφ : Nat.totient ((2 * z) ^ 2) = 4 * Nat.totient (z ^ 2) := by
        rw [show (2 * z) ^ 2 = 2 * (2 * z ^ 2) by ring,
          Nat.totient_two_mul_of_even hz4, Nat.totient_two_mul_of_even hz2]
        omega
      refine ⟨2 * z, 2 * x, 2 * y, by omega, ⟨z, by omega⟩, ?_, ?_⟩
      · rw [show (2 * z) ^ 2 = 4 * z ^ 2 by ring]; omega
      · rw [hφ, hmul, show 4 * (4 * k) - 4 * Nat.totient (z ^ 2) =
            4 * (4 * k - Nat.totient (z ^ 2)) by omega, hxy]
        ring
    · obtain ⟨z, hz, hzsq, hze, hp⟩ := h2 n hn h4 h16 h8 h56
      obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.mpr hp
      exact ⟨z, x, y, hz, hze, hzsq, hxy⟩

private theorem exception_certificate {n : ℕ}
    (hfinite : ∀ z x y : Fin 6, (z : ℕ) ≠ 0 → (z : ℕ) ^ 2 ≤ n →
      n ≠ Nat.totient ((z : ℕ) ^ 2) + (x : ℕ) ^ 2 + (y : ℕ) ^ 2 ∨
        ¬ Even ((x : ℕ) * (y : ℕ) * (z : ℕ)))
    (hn : n ≤ 32)
    (hexists : ∃ z : ℕ, 0 < z ∧
      (∃ x y : ℤ, (n : ℤ) - (Nat.totient (z ^ 2) : ℤ) = x ^ 2 + y ^ 2 ∧
        Even (x * y * (z : ℤ))) ∧
      ∀ k : ℕ, 0 < k → k < z → Nat.totient (k ^ 2) < n) : ¬ a n ^ 2 ≤ n := by
  intro hsmall
  obtain ⟨hz, ⟨x, y, hxy, hEven⟩, _⟩ := Nat.sInf_mem (s := {z : ℕ | 0 < z ∧
    (∃ x y : ℤ, (n : ℤ) - (Nat.totient (z ^ 2) : ℤ) = x ^ 2 + y ^ 2 ∧
      Even (x * y * (z : ℤ))) ∧
    ∀ k : ℕ, 0 < k → k < z → Nat.totient (k ^ 2) < n}) hexists
  change 0 < a n at hz
  change (n : ℤ) - (Nat.totient (a n ^ 2) : ℤ) = x ^ 2 + y ^ 2 at hxy
  change Even (x * y * (a n : ℤ)) at hEven
  have habs : n = Nat.totient (a n ^ 2) + x.natAbs ^ 2 + y.natAbs ^ 2 := by
    have heq : (n : ℤ) = (Nat.totient (a n ^ 2) : ℤ) + |x| ^ 2 + |y| ^ 2 := by
      rw [sq_abs, sq_abs]
      omega
    exact_mod_cast (by simpa only [← Int.natCast_natAbs] using heq :
      (n : ℤ) = (Nat.totient (a n ^ 2) : ℤ) + (x.natAbs : ℤ) ^ 2 + (y.natAbs : ℤ) ^ 2)
  have hz6 : a n < 6 := by nlinarith
  have hx6 : x.natAbs < 6 := by nlinarith
  have hy6 : y.natAbs < 6 := by nlinarith
  obtain ⟨w, hw⟩ := hEven
  rw [← two_mul] at hw
  have hpar := congrArg Int.natAbs hw
  simp only [Int.natAbs_mul, Int.natAbs_natCast, show (2 : ℤ).natAbs = 2 by rfl] at hpar
  exact (hfinite ⟨a n, hz6⟩ ⟨x.natAbs, hx6⟩ ⟨y.natAbs, hy6⟩ hz.ne' hsmall).elim
    (fun h => h habs) (fun h => h ⟨w.natAbs, by simpa only [two_mul] using hpar⟩)

private theorem exceptions {n : ℕ} (hn : n ∈ ({3, 8, 13, 32} : Finset ℕ)) : ¬ a n ^ 2 ≤ n := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · refine exception_certificate (by decide) (by decide) ⟨2, by decide, ⟨0, 1, by decide,
        ⟨0, by decide⟩⟩, fun k hk hk' => ?_⟩
    interval_cases k; decide
  · refine exception_certificate (by decide) (by decide) ⟨4, by decide, ⟨0, 0, by decide,
        ⟨0, by decide⟩⟩, fun k hk hk' => ?_⟩
    interval_cases k <;> decide
  · refine exception_certificate (by decide) (by decide) ⟨4, by decide, ⟨1, 2, by decide,
        ⟨4, by decide⟩⟩, fun k hk hk' => ?_⟩
    interval_cases k <;> decide
  · refine exception_certificate (by decide) (by decide) ⟨6, by decide, ⟨2, 4, by decide,
        ⟨24, by decide⟩⟩, fun k hk hk' => ?_⟩
    interval_cases k <;> decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262750.main := by
  intro h1 h2 n hn
  refine ⟨fun h hs => exceptions hs h, fun he => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
  obtain ⟨h3, h8, h13, h32⟩ := he
  by_cases h4 : 4 ∣ n
  · by_cases h56 : n = 56
    · subst n
      exact bound_of_witness (z := 5) (x := 0) (y := 6) (by decide) (by decide) (by decide)
        ⟨0, by decide⟩
    obtain ⟨z, x, y, hz, hze, hzsq, hxy⟩ := even_witness h2 n hn h4 h8 h32 h56
    exact bound_of_witness hz hzsq (cast_complement hzsq hxy) (hze.mul_left (x * y)).natCast
  · exact bound_of_factor_test h1 hn h4 h3 h13

end OMA.R_oeis_a262750_R1
