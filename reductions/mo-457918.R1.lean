import OMAStatements.S_mo_457918

namespace OMA.R_mo_457918_R1

open OMA.S_mo_457918 Finset

/-- Reindex the distinct-prime-divisor weight by the prime and its cofactor. -/
def H1 : Prop := ∀ (N : ℕ) (f : ℕ → ℂ),
  (∑ n ∈ Icc 1 N, (ArithmeticFunction.cardDistinctFactors n : ℂ) * f n) =
    ∑ p ∈ Nat.primesLE N, ∑ m ∈ range (N/p), f (p*(m+1))

/-- Complete periods cancel, except for the contribution at a prime equal to the modulus. -/
def H2 : Prop := ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (p N : ℕ), p.Prime →
  let K (n : ℕ) : ℂ := ∑ a : (ZMod q)ˣ,
    ZMod.stdAddChar (↑(a⁻¹) : ZMod q) * ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q))
  (∑ m ∈ range N, K (p*(m+1))) =
    if p = q then -(N : ℂ) else ∑ m ∈ range (N%q), K (p*(m+1))

/-- A bound for the sum of the incomplete periods over the nonresonant primes. -/
def H3 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (q : ℕ) [NeZero q],
  1 < q → (q : ℝ) ≤ Real.sqrt x →
  ‖∑ p ∈ (Nat.primesLE ⌊x⌋₊).erase q, ∑ m ∈ range ((⌊x⌋₊/p)%q),
    ∑ a : (ZMod q)ˣ, ZMod.stdAddChar (↑(a⁻¹) : ZMod q) *
      ZMod.stdAddChar (((p*(m+1) : ℕ) : ZMod q) * (a : ZMod q))‖ ≤ C * x

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_457918.main := by
  intro divisors period ⟨C, hC, bound⟩
  refine ⟨C+1, by linarith, ?_⟩
  intro x q _ hq hroot
  let N := ⌊x⌋₊
  let K (n : ℕ) : ℂ := ∑ a : (ZMod q)ˣ,
    ZMod.stdAddChar (↑(a⁻¹) : ZMod q) * ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q))
  let full (p : ℕ) : ℂ := ∑ m ∈ range (N/p), K (p*(m+1))
  let tail (p : ℕ) : ℂ := ∑ m ∈ range ((N/p)%q), K (p*(m+1))
  let P := Nat.primesLE N
  have hw : (∑ a : (ZMod q)ˣ, ZMod.stdAddChar (↑(a⁻¹) : ZMod q) * innerSum x (a : ZMod q)) =
      ∑ n ∈ Icc 1 N, (ArithmeticFunction.cardDistinctFactors n : ℂ) * K n := by
    unfold innerSum K
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => sum_congr rfl fun a _ => ?_
    ring
  rw [hw, divisors N K]
  change ‖∑ p ∈ P, full p‖ ≤ (C+1)*x
  have he (p : ℕ) (hp : p ∈ P.erase q) : full p = tail p := by
    obtain ⟨hpq, hm⟩ := mem_erase.mp hp
    simpa only [full, tail, if_neg hpq] using period q hq p (N/p) (Nat.mem_primesLE.mp hm).2
  have hx : 0 ≤ x := (Real.sqrt_pos.mp (lt_of_lt_of_le (by exact_mod_cast (show 0 < q by omega)) hroot)).le
  have hN : (N : ℝ) ≤ x := Nat.floor_le hx
  have hl : ‖∑ p ∈ P.erase q, tail p‖ ≤ C*x := bound x q hq hroot
  have sumTail : (∑ p ∈ P.erase q, full p) = ∑ p ∈ P.erase q, tail p := sum_congr rfl he
  by_cases h : q ∈ P
  · have hres : full q = -((N/q : ℕ) : ℂ) := by
      simpa only [full, if_pos (show q = q from rfl), if_true] using
        period q hq q (N/q) (Nat.mem_primesLE.mp h).2
    rw [← sum_erase_add P full h, sumTail, hres, ← sub_eq_add_neg]
    have hdiv : ((N/q : ℕ) : ℝ) ≤ x := (by exact_mod_cast Nat.div_le_self N q :
      ((N/q : ℕ) : ℝ) ≤ (N : ℝ)).trans hN
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_natCast]
    linarith
  · rw [← erase_eq_of_notMem h, sumTail]
    linarith

end OMA.R_mo_457918_R1
