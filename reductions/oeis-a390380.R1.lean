import OMAStatements.S_oeis_a390380

-- Reduction oeis-a390380.R1 of A390380: integers not of the form x^2 + y^2 - z^2 with x^2, y^2, z^2 ≤ k.
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: 6563 has no representation (a finite check over |x|, |y|, |z| ≤ 81, since 82^2 > 6563).
-- What remains: every k > 6563 has one, split into a finite range (H1) and the tail (H2).

namespace OMA.R_oeis_a390380_R1

/-- Finite range: every `6563 < k < 10^6` is `x^2 + y^2 - z^2` with `x^2, y^2, z^2 ≤ k`. -/
def H1 : Prop :=
  ∀ k : ℤ, 6563 < k → k < 10 ^ 6 → ∃ x y z : ℤ,
    x ^ 2 ≤ k ∧ y ^ 2 ≤ k ∧ z ^ 2 ≤ k ∧ x ^ 2 + y ^ 2 - z ^ 2 = k

/-- Tail: every `k ≥ 10^6` is `x^2 + y^2 - z^2` with `x^2, y^2, z^2 ≤ k`. -/
def H2 : Prop :=
  ∀ k : ℤ, 10 ^ 6 ≤ k → ∃ x y z : ℤ,
    x ^ 2 ≤ k ∧ y ^ 2 ≤ k ∧ z ^ 2 ≤ k ∧ x ^ 2 + y ^ 2 - z ^ 2 = k

/-- The finite check behind `6563 ∈ exceptions`. -/
theorem fin_check : ∀ c < 82, ∀ a < 82, ∀ b < 82, a * a + b * b ≠ 6563 + c * c := by
  decide +kernel

theorem natAbs_lt_82 {x : ℤ} (hx : x ^ 2 ≤ 6563) : x.natAbs < 82 := by
  by_contra h
  have h82 : (82 : ℤ) ≤ |x| := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast not_lt.mp h
  have : (82 : ℤ) ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (by norm_num) h82 2
  linarith

theorem natAbs_sq (x : ℤ) : ((x.natAbs * x.natAbs : ℕ) : ℤ) = x ^ 2 := by
  rw [Int.natCast_mul, Int.natAbs_mul_self', sq]

theorem mem_6563 : (6563 : ℤ) ∈ OMA.S_oeis_a390380.exceptions := by
  rintro ⟨x, y, z, hx, hy, hz, h⟩
  have key : x.natAbs * x.natAbs + y.natAbs * y.natAbs = 6563 + z.natAbs * z.natAbs := by
    have : ((x.natAbs * x.natAbs + y.natAbs * y.natAbs : ℕ) : ℤ)
        = ((6563 + z.natAbs * z.natAbs : ℕ) : ℤ) := by
      push_cast
      rw [abs_mul_abs_self, abs_mul_abs_self, abs_mul_abs_self]
      linear_combination h
    exact_mod_cast this
  exact fin_check _ (natAbs_lt_82 hz) _ (natAbs_lt_82 hx) _ (natAbs_lt_82 hy) key

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390380.main := by
  intro h1 h2
  refine ⟨mem_6563, ?_⟩
  intro k hk
  by_contra hle
  have hlt : 6563 < k := not_le.mp hle
  apply hk
  exact if hs : k < 10 ^ 6 then h1 k hlt hs else h2 k (not_lt.mp hs)

end OMA.R_oeis_a390380_R1
