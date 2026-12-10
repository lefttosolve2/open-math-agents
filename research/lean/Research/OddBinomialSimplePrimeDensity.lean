import Research.PolynomialSimplePrimeDensity
import Mathlib.GroupTheory.OrderOfElement

/-! Odd binomials have simple roots on the reduced progression minus one
modulo their degree. This includes irreducible pure cubics. -/

open Finset Polynomial Filter

namespace CubeCheck.Density

/-- Primes supporting a simple root of an integral polynomial. -/
def simpleRootPrimes (F : ℤ[X]) : Set Nat.Primes :=
  {p | ∃ a : ℕ, a < p.val ∧ (p.val : ℤ) ∣ F.eval a ∧ ¬ (p.val : ℤ) ∣ F.derivative.eval a}

/-- A reduced progression supplies arbitrarily large reciprocal mass above any cutoff. -/
theorem progression_mass_above {m : ℕ} [NeZero m] (z : ZMod m) (unit : IsUnit z)
    (cutoff : ℕ) (bound : ℝ) :
    ∃ B : Finset Nat.Primes, (∀ p ∈ B, cutoff < p.val ∧ (p.val : ZMod m) = z) ∧
      bound < ∑ p ∈ B, (1 : ℝ) / p := by
  classical
  let good (n : ℕ) := n.Prime ∧ cutoff < n ∧ (n : ZMod m) = z
  have big : ∃ N : ℕ, bound < ∑ i ∈ range N, if good i then (1:ℝ)/i else 0 := by
    by_contra! upper
    apply A327468.prime_reciprocals_in_progression z unit
    have h : Summable (fun i : ℕ => if good i then (1:ℝ)/i else 0) :=
      summable_of_sum_range_le (fun i => by split_ifs <;> positivity) upper
    apply h.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop cutoff] with n hn
    simp [good, hn]
  obtain ⟨N,large⟩ := big
  let S := (range N).filter good
  have inS (n : S) : good n.val := (mem_filter.mp n.property).2
  let e : S ↪ Nat.Primes := ⟨fun i => ⟨i.val,(inS i).1⟩,
    fun i j h => Subtype.ext (congrArg (fun q : Nat.Primes => q.val) h)⟩
  refine ⟨S.attach.map e, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, _, rfl⟩ := mem_map.mp hq
    exact (inS i).2
  · rw [sum_map]
    change bound < ∑ i ∈ S.attach, (1:ℝ)/i.val
    rw [sum_attach S (fun i => (1:ℝ)/i)]
    simpa [S, sum_filter] using large

private theorem coprime_of_neg_one {p d : ℕ} (prime : p.Prime) (odd : Odd d)
    (divides : d ∣ p+1) : (p-1).Coprime d := by
  apply Nat.coprime_of_dvd
  intro q hq qminus qd
  have diff := Nat.dvd_sub (qd.trans divides) qminus
  have ppos := prime.pos
  have qtwo : q ∣ 2 := by rwa [show p + 1 - (p-1) = 2 by omega] at diff
  have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp qtwo
  subst q
  exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr qd)

private theorem nonzero_reduction (p : Nat.Primes) (z : ℤ) (hz : z ≠ 0)
    (small : z.natAbs < p.val) : (z : ZMod p.val) ≠ 0 := by
  intro eq
  have div := (ZMod.intCast_zmod_eq_zero_iff_dvd z p.val).mp eq
  exact (Nat.not_le_of_lt small) (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp div))

/-- A prime above the coefficients and degree, congruent to −1 modulo the odd
degree, supports a simple root of A Xᵈ + B. -/
theorem odd_binomial_simple_root (A B : ℤ) (ha : A ≠ 0) (hb : B ≠ 0) {d : ℕ}
    (odd : Odd d) (p : Nat.Primes) (large : max d (max A.natAbs B.natAbs) < p.val)
    (cong : (p.val : ZMod d) = -1) :
    p ∈ simpleRootPrimes (C A * X^d + C B) := by
  have dp : 0 < d := Nat.pos_of_ne_zero (fun e => by simp [e] at odd)
  let : NeZero d := ⟨dp.ne'⟩
  let : Fact p.val.Prime := ⟨p.property⟩
  have hplus : d ∣ p.val+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by simp [cong])
  have cop : (Nat.card (ZMod p.val)ˣ).Coprime d := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime p.property]
    exact coprime_of_neg_one p.property odd hplus
  have a0 := nonzero_reduction p A ha ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt large))
  have b0 := nonzero_reduction p B hb ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt large))
  have d0 : (d : ZMod p.val) ≠ 0 := by
    intro eq
    have dvd := (ZMod.natCast_eq_zero_iff _ _).mp eq
    exact (not_le_of_gt ((le_max_left _ _).trans_lt large)) (Nat.le_of_dvd dp dvd)
  let target : (ZMod p.val)ˣ := Units.mk0 (-(B : ZMod p.val)/A) (div_ne_zero (neg_ne_zero.mpr b0) a0)
  obtain ⟨u,hu⟩ := cop.pow_left_bijective.surjective target
  let x : ZMod p.val := u
  have xp : x ^ d = -(B : ZMod p.val) / A := congrArg Units.val hu
  have root : (A : ZMod p.val) * x^d + B = 0 := by
    rw [xp, mul_comm, div_mul_cancel₀ _ a0, neg_add_cancel]
  have der : (A : ZMod p.val) * ((d : ZMod p.val) * x^(d-1)) ≠ 0 :=
    mul_ne_zero a0 (mul_ne_zero d0 (pow_ne_zero _ u.ne_zero))
  refine ⟨x.val, ZMod.val_lt _, ?_, ?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa using root
  · intro eq
    apply der
    simpa [derivative_X_pow, mul_comm, mul_assoc, mul_left_comm] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr eq

theorem odd_binomial_prime_mass (A B : ℤ) (ha : A ≠ 0) (hb : B ≠ 0) {d : ℕ}
    (odd : Odd d) (bound : ℝ) : ∃ S : Finset Nat.Primes,
    (∀ p ∈ S, p ∈ simpleRootPrimes (C A * X^d + C B)) ∧ bound < ∑ p ∈ S, (1:ℝ)/p := by
  let : NeZero d := ⟨fun e => by simp [e] at odd⟩
  obtain ⟨S,mem,big⟩ := progression_mass_above (-1 : ZMod d) isUnit_one.neg
    (max d (max A.natAbs B.natAbs)) bound
  exact ⟨S, fun p hp => odd_binomial_simple_root A B ha hb odd p (mem p hp).1 (mem p hp).2, big⟩

theorem odd_binomial_zero_density (A B : ℤ) (ha : A ≠ 0) (hb : B ≠ 0) {d : ℕ}
    (odd : Odd d) (k : ℕ) : UniformBlockDensity.ZeroDensity
      (fewSimpleValues (fun n => (A*(n:ℤ)^d+B).natAbs) k) := by
  let F : ℤ[X] := C A * X^d + C B
  have h := polynomial_zero_density_of_simple_primes F k (simpleRootPrimes F)
    (odd_binomial_prime_mass A B ha hb odd) (fun _ h => h)
  simpa [F] using h

end CubeCheck.Density

#print axioms CubeCheck.Density.odd_binomial_prime_mass
#print axioms CubeCheck.Density.odd_binomial_zero_density
