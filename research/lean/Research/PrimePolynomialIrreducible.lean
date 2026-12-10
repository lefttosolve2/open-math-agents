import Mathlib

/-!
# Two prerequisites for simultaneous prime values in OEIS A283450

The irreducible-factor norm calculation adapts Mathlib.FieldTheory.KummerPolynomial,
copyright (c) 2023 Andrew Yang and Patrick Lutz, licensed under Apache 2.0.

The norm of a root of an irreducible factor of Xⁿ − a gives a rational q
such that qⁿ = aᵈ, where d is the factor's degree. For a = (n−1)/n,
the reduced numerator and denominator are consecutive positive integers.
They cannot both be powers of the same exponent ≥ 2, forcing n ∣ d.

Dirichlet's theorem also yields arbitrarily large prime inputs at which both
the input and every polynomial value are coprime to any prescribed modulus.
-/

namespace PrimePolynomialIrreducible
open Polynomial
open scoped Polynomial

/-- Consecutive positive integers cannot both be powers of the same exponent. -/
private theorem notConsecutivePowers {u v k : ℕ} (hu : 0 < u) (hk : 2 ≤ k) :
    v ^ k ≠ u ^ k + 1 := by
  intro h
  have huv : u < v := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle k
    omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) (by omega)
  have hpow : u ^ j < v ^ j := Nat.pow_lt_pow_left huv (by omega)
  rw [pow_succ, pow_succ] at h
  have := Nat.pow_pos hu (n := j)
  nlinarith

/-- The rational number k/(k+1) has no d-th root in ℚ when k>0 and d≥2. -/
private theorem fractionNotPower (k : ℕ) (hk : 0 < k) (d : ℕ) (hd : 2 ≤ d) (q : ℚ) :
    q ^ d ≠ (k : ℚ) / (k + 1) := by
  intro heq
  let a : ℤ := k
  let b : ℤ := (k + 1 : ℕ)
  have hab : a.natAbs.Coprime b.natAbs := by
    change k.Coprime (k+1)
    simp
  have hb : 0 < b := by simp [b]
  have hr : q ^ d = (a : ℚ) / b := by simpa [a,b] using heq
  have den : ((q ^ d).den : ℤ) = b :=
    (congrArg (fun r : ℚ => (r.den : ℤ)) hr).trans (Rat.den_div_eq_of_coprime hb hab)
  have num := congrArg Rat.num hr
  rw [Rat.num_pow, Rat.num_div_eq_of_coprime hb hab] at num
  have num' : q.num.natAbs ^ d = k := by
    simpa [a,Int.natAbs_pow] using congrArg Int.natAbs num
  have den' : q.den ^ d = k + 1 := by
    change ((q.den ^ d : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) at den
    exact_mod_cast den
  have hpos : 0 < q.num.natAbs := by
    by_contra! hz
    have hzero : q.num.natAbs = 0 := by omega
    simp [hzero, Nat.ne_of_gt (show 0 < d by omega)] at num'
    omega
  exact notConsecutivePowers hpos hd (v := q.den) (by omega)

private theorem degreeDivisible (a : ℚ) (ha : 0 < a)
    (h : ∀ d, 2 ≤ d → ∀ b : ℚ, b ^ d ≠ a)
    (n m : ℕ) (hn : 0 < n) (q : ℚ) (hqm : q ^ n = a ^ m) : n ∣ m := by
  obtain ⟨u, v, huv, hnu, hmv⟩ := Nat.exists_coprime n m
  have hg := Nat.gcd_pos_of_pos_left m hn
  have key : (|q| ^ u) ^ (n.gcd m) = (a ^ v) ^ (n.gcd m) := by
    simp only [← pow_mul, ← hnu, ← hmv, ← abs_pow, hqm, abs_of_pos (pow_pos ha _)]
  have heq := (pow_left_inj₀ (pow_nonneg (abs_nonneg _) u) (pow_nonneg ha.le v) hg.ne').mp key
  have hu : u = 1 := by
    by_contra hne
    have hpos : u ≠ 0 := by rintro rfl; simp at hnu; omega
    obtain ⟨b, hb⟩ := (pow_mem_range_pow_of_coprime huv.symm a).mp ⟨|q|, heq⟩
    exact h u (by omega) b hb
  rw [hu, one_mul] at hnu
  exact dvd_trans (dvd_of_eq hnu) (Nat.gcd_dvd_right n m)

/-- The normalized form of n Xⁿ − n + 1 is irreducible over ℚ for every n>1. -/
theorem irreducible (k : ℕ) (hk : 0 < k) :
    Irreducible (X ^ (k + 1) - C ((k : ℚ) / (k + 1))) := by
  let n := k + 1
  let a : ℚ := (k : ℚ) / (k + 1)
  change Irreducible (X ^ n - C a)
  have hn : 0 < n := Nat.succ_pos _
  have ha : 0 < a := by dsimp [a]; positivity
  have hnz := X_pow_sub_C_ne_zero hn a
  have hnu : ¬ IsUnit (X ^ n - C a) := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_X_pow_sub_C hn, Nat.cast_eq_zero]
    exact hn.ne'
  obtain ⟨g, hg, hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hnu hnz
  have key : (Algebra.norm ℚ (AdjoinRoot.root g)) ^ n = a ^ g.natDegree := by
    have he := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hdiv (AdjoinRoot.eval₂_root g)
    rw [eval₂_sub, eval₂_pow, eval₂_C, eval₂_X, sub_eq_zero] at he
    rw [← map_pow, he, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
      (AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim hg.ne_zero]
  have hle := Nat.le_of_dvd (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hg))
    (degreeDivisible a ha (fractionNotPower k hk) n g.natDegree hn _ key)
  exact (associated_of_dvd_of_natDegree_le hdiv hnz (natDegree_X_pow_sub_C.le.trans hle)).irreducible hg


/-- The original integer-coefficient polynomial is irreducible over the rationals. -/
theorem value_irreducible (n : ℕ) (hn : 1 < n) :
    Irreducible (C (n : ℚ) * X ^ n - C ((n : ℚ) - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
  have h0 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hmul : ((k : ℚ) + 1) * ((k : ℚ) / (k + 1)) = k := by field_simp
  have hu : IsUnit (C ((k : ℚ) + 1)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr h0)
  have hirr := (irreducible_isUnit_mul hu).mpr (irreducible k (by omega))
  simpa only [mul_sub, ← map_mul, hmul, Nat.cast_succ, add_sub_cancel_right] using hirr

/-- For any prescribed modulus, arbitrarily large primes survive simultaneous trial
division for the input and the outputs of every exponent. -/
theorem prime_inputs_coprime_all_values (M B : ℕ) (hM : M ≠ 0) :
    ∃ p > B, p.Prime ∧ ∀ n : ℕ, (p * (n * (p ^ n - 1) + 1)).Coprime M := by
  obtain ⟨p, hB, hp, hres⟩ := Nat.forall_exists_prime_gt_and_modEq B hM (Nat.coprime_one_left M)
  refine ⟨p, hB, hp, fun n => ?_⟩
  have hp1 : 1 ≡ p ^ n [MOD M] := by simpa using (hres.pow n).symm
  have hzero := Nat.modEq_zero_iff_dvd.mpr hp1.dvd'
  have hval : n * (p ^ n - 1) + 1 ≡ 1 [MOD M] := by
    simpa using (hzero.mul_left n).add_right 1
  apply Nat.coprime_of_mul_modEq_one 1
  simpa using hres.mul hval

end PrimePolynomialIrreducible

#print axioms PrimePolynomialIrreducible.value_irreducible
#print axioms PrimePolynomialIrreducible.prime_inputs_coprime_all_values
