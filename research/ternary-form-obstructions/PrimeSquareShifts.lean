import SparseCoordinateCover
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace TernaryObstructions.PrimeSquareShifts
open SparseCoordinateCover

/-- Every odd input has a square shift which is itself a square. -/
theorem square_at_half {y : ℕ} (odd : Odd y) : y + (y / 2) ^ 2 = (y / 2 + 1) ^ 2 := by
  obtain ⟨k, hk⟩ := odd
  have hy : y / 2 = k := by omega
  rw [hy, hk]
  ring

/-- For a prime, the only possible square shift that is itself a square comes
from the factorization p = (w-z)(w+z). -/
theorem square_shift_unique {p z w : ℕ} (pp : p.Prime)
    (sq : p + z^2 = w^2) : z = p/2 ∧ w = p/2+1 := by
  have zw : z < w := by
    by_contra! le
    have := Nat.pow_le_pow_left le 2
    have := pp.pos
    omega
  have sub := Nat.sub_add_cancel zw.le
  have fact : (w - z) * (w + z) = p := by
    nlinarith only [sq, congrArg (fun t : ℕ => t * (w+z)) sub]
  have d : w-z ∣ p := fact ▸ dvd_mul_right _ _
  rcases (Nat.dvd_prime pp).mp d with one | eqp
  · rw [one, Nat.one_mul] at fact
    omega
  · have pos := pp.pos
    rw [eqp] at fact
    have rhs : w+z=1 := Nat.eq_of_mul_eq_mul_left pos (by simpa using fact)
    have := pp.two_le
    omega

/-- Dividing by four transfers an odd square shift to a shift of t(t+1). -/
theorem pronic_exclusion {a p : ℕ} (three : p % 4 = 3)
    (avoid : ∀ z < a, ¬∃ x y : ℕ, p + z^2 = x^2+y^2)
    (t : ℕ) (low : 2*t+1 < a) : ¬∃ x y : ℕ, (p+1)/4+t*(t+1)=x^2+y^2 := by
  rintro ⟨x, y, rep⟩
  apply avoid _ low
  refine ⟨2*x, 2*y, ?_⟩
  have h : 4*((p+1)/4) = p+1 := by omega
  nlinarith only [h, congrArg (fun n : ℕ => 4*n) rep]

/-- Both integral normal forms of a monic quadratic inherit the same finite
gap. The bounds on u allow the logarithmic scale to pass to the new shift. -/
theorem monic_quadratic_exclusion {a p : ℕ} (three : p % 4 = 3)
    (avoid : ∀ z < a, ¬∃ x y : ℕ, p + z^2 = x^2+y^2)
    (b c : ℕ) (pc : 4*c ≤ p) :
    ∃ u : ℕ, (p+1)/4 ≤ u+c ∧ u ≤ p+(b+1)^2 ∧
      ∀ t : ℕ, 2*t+b+1 < a → ¬∃ x y : ℕ, u+(t^2+b*t+c)=x^2+y^2 := by
  rcases Nat.even_or_odd b with ⟨k, hk⟩ | ⟨k, hk⟩
  · let u := p+k^2-c
    have eq : u+c = p+k^2 := Nat.sub_add_cancel (by omega)
    refine ⟨u, by omega, ?_, ?_⟩
    · nlinarith only [eq, hk, Nat.zero_le c, Nat.zero_le k,
        Nat.pow_le_pow_left (show k ≤ b+1 by omega) 2]
    · rintro t ht ⟨x, y, rep⟩
      apply avoid (t+k) (by omega) ⟨x,y,?_⟩
      rw [←rep, hk]
      nlinarith only [eq]
  · let u := (p+1)/4+k*(k+1)-c
    have eq : u+c = (p+1)/4+k*(k+1) := Nat.sub_add_cancel (by omega)
    refine ⟨u, by omega, ?_, ?_⟩
    · have h : (p+1)/4 ≤ p := by omega
      rw [hk]
      nlinarith only [eq, h, Nat.zero_le c, Nat.zero_le k, Nat.zero_le (k^2)]
    · rintro t ht ⟨x, y, rep⟩
      apply pronic_exclusion three avoid (t+k) (by omega) ⟨x,y,?_⟩
      rw [←rep, hk]
      nlinarith only [eq]

/-- Every member of this reduced class misses sums of two squares before a,
and every member has a later square shift. The conclusion forces p≥2a+1. -/
theorem reduced_shift_class {a D : ℕ} (cover : Covers a D) (oddD : D % 2 = 1)
    (unit : a.Coprime D) :
    ∃ r : ℕ, r.Coprime (4 * D) ∧ ∀ p : ℕ, p ≡ r [MOD 4 * D] →
      2*a+1 ≤ p ∧ p % 4 = 3 ∧
      (∀ z < a, ¬∃ x t : ℕ, p + z^2 = x^2+t^2) ∧ p + (p/2)^2 = (p/2+1)^2 := by
  let s := D - a ^ 2 % D
  have pos : 0 < D := by omega
  have sDv : D ∣ s + a ^ 2 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    have sm : s + a ^ 2 % D = D := Nat.sub_add_cancel (Nat.mod_lt _ pos).le
    rw [Nat.mod_add_mod, sm, Nat.mod_self]
  have sCoprime : s.Coprime D := by
    apply Nat.coprime_of_dvd
    intro q qp qs qD
    have qa : q ∣ a ^ 2 := (Nat.dvd_add_iff_right qs).mpr (qD.trans sDv)
    exact qp.coprime_iff_not_dvd.mp (unit.of_dvd_left (qp.dvd_of_dvd_pow qa)) qD
  have cu : (2 : ℕ).Coprime D := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have four : (4 : ℕ).Coprime D := cu.pow_left 2
  obtain ⟨r, r4, rD⟩ := Nat.chineseRemainder four 3 s
  have unit4 : r.Coprime 4 := r4.gcd_eq.trans (by decide : Nat.gcd 3 4 = 1)
  refine ⟨r, Nat.coprime_mul_iff_right.mpr ⟨unit4, rD.gcd_eq.trans sCoprime⟩, ?_⟩
  intro p h
  have p4 : p % 4 = 3 := (h.of_dvd (dvd_mul_right 4 D)).trans r4
  have pD := (h.of_dvd (dvd_mul_left D 4)).trans rD
  have sum := pD.add_right (a ^ 2)
  have block := positive_square_shifts cover p4 ((sum.dvd_iff (dvd_refl D)).mpr sDv)
  have sq := square_at_half (y:=p) (Nat.odd_iff.mpr (by omega))
  have low : a ≤ p / 2 := by
    by_contra! lt
    exact block _ lt ⟨p/2+1, 0, by simpa using sq⟩
  exact ⟨by omega, p4, block, sq⟩

/-- Beyond any prescribed bound there is a prime for which none of the first
2^(k+1) square shifts is a sum of two squares. -/
theorem arbitrarily_large_prime_shifts (k lower : ℕ) :
    ∃ p > lower, p.Prime ∧ p % 4 = 3 ∧
      (∀ z < 2^(k+1), ¬∃ x t : ℕ, p + z^2 = x^2+t^2) ∧
      p + (p/2)^2 = (p/2+1)^2 := by
  let a := 2 ^ (k+1)
  have ae : Even a := by simp [a, pow_succ]
  have oddD := modulus_odd a ae
  have u2 : (2 : ℕ).Coprime (modulus a) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  obtain ⟨r, unit, cls⟩ := reduced_shift_class (selected_covers a ae) oddD (u2.pow_left (k+1))
  have pos : 4 * modulus a ≠ 0 := by omega
  obtain ⟨p, big, prime, cong⟩ := Nat.forall_exists_prime_gt_and_modEq lower pos unit
  obtain ⟨_, four, block, rep⟩ := cls p cong
  exact ⟨p, big, prime, four, block, rep⟩

/-- A sublinear logarithmic cost for coprime covers, coupled with a
least-prime estimate, makes the first represented shift exceed any
prescribed multiple of the natural logarithm of the prime. -/
theorem superlog_prime_shifts_of_small_covers {C L : ℝ} (hc : 0 ≤ C) (hl : 0 ≤ L)
    (least : ∀ m r : ℕ, 0 < m → r.Coprime m →
      ∃ p : ℕ, p.Prime ∧ p ≡ r [MOD m] ∧ Real.log p ≤ C + L * Real.log m)
    (small : ∀ A : ℝ, 0 ≤ A → ∀ lower : ℕ, ∃ a > lower, ∃ D : ℕ,
      Covers a D ∧ D % 2 = 1 ∧ a.Coprime D ∧ A * (1 + Real.log (4 * D : ℕ)) < a)
    (K : ℝ) (hk : 0 ≤ K) (lower : ℕ) :
    ∃ p > lower, p.Prime ∧ p % 4 = 3 ∧
      (∀ x t z : ℕ, p + z^2 = x^2 + t^2 → K * Real.log p < z) ∧
      p + (p/2)^2 = (p/2+1)^2 := by
  obtain ⟨a, beyond, D, cover, oddD, cop, size⟩ :=
    small (K * (C + L + 1)) (by positivity) lower
  have pos : 0 < 4 * D := by omega
  obtain ⟨r, unit, cls⟩ := reduced_shift_class cover oddD cop
  obtain ⟨p, prime, cong, logBound⟩ := least _ r pos unit
  obtain ⟨large, four, block, rep⟩ := cls p cong
  refine ⟨p, by omega, prime, four, ?_, rep⟩
  intro x t z hz
  have az : a ≤ z := by by_contra! lt; exact block _ lt ⟨x, t, hz⟩
  have logNonneg : 0 ≤ Real.log (4 * D : ℕ) := Real.log_natCast_nonneg _
  have bound : Real.log p ≤ (C + L + 1) * (1 + Real.log (4 * D : ℕ)) := by
    nlinarith [mul_nonneg hc logNonneg]
  have smallLog := mul_le_mul_of_nonneg_left bound hk
  have realAZ : (a : ℝ) ≤ z := by exact_mod_cast az
  linarith [show K * ((C + L + 1) * (1 + Real.log (4 * D : ℕ))) < a by simpa only [mul_assoc] using size]

end TernaryObstructions.PrimeSquareShifts
