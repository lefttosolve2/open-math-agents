import OMAReductions.R_oeis_a301375_R1
import Mathlib

/-!
# Proof of oeis-a301375.R1.H1 (Legendre's Three-Square Theorem)

We prove that every natural number `n` with `¬ 4 ∣ n` and `n % 8 ≠ 7` is a sum of three
squares of natural numbers, via Ankeny's (1957) lattice method streamlined to an integral
unimodular lattice in `ℝ^3`:
1. Using Dirichlet's theorem on primes in arithmetic progressions and quadratic reciprocity
   for the Jacobi symbol, for every `m ≥ 3` with `¬ 4 ∣ m` and `m % 8 ≠ 7`, we find `d > 0`
   coprime to `m` and integers `t, s, b` such that `d ∣ b^2 + m`, `m ∣ t^2 + d`, and
   `m ∣ t * s - 1`.
2. This yields an explicit basis `v₀, v₁, v₂` of `EuclideanSpace ℝ (Fin 3)` with determinant `1`,
   integral Gram matrix (`⟪v i, v j⟫_ℝ ∈ ℤ`), and `‖v 2‖^2 = m`.
3. Applying Minkowski's convex body theorem to the open ball of radius `√2` produces a unit
   lattice vector `e₁` (`‖e₁‖^2 = 1`).
4. Extending `e₁` to a `ℤ`-basis via `SL₃(ℤ)` Bézout steps, projecting orthogonally onto `e₁ᗮ`,
   and applying elementary 2D Gauss reduction on the resulting unimodular `2 × 2` integral
   Gram matrix produces orthonormal lattice vectors `e₂, e₃`.
5. Expanding `v 2` in the orthonormal basis `{e₁, e₂, e₃}` expresses `m = ‖v 2‖^2` as the sum
   of three integer squares `⟪v 2, e₁⟫^2 + ⟪v 2, e₂⟫^2 + ⟪v 2, e₃⟫^2`.
-/

namespace OMA.P_oeis_a301375_R1_H1

open scoped InnerProductSpace
open MeasureTheory

/-! ### Part 1: Dirichlet + Quadratic Reciprocity parameters `(d, t, s, b)` -/

private lemma exists_prime_crt (a₁ m₁ a₂ m₂ B : ℕ) (hcop : Nat.Coprime m₁ m₂)
    (h1 : Nat.Coprime a₁ m₁) (h2 : Nat.Coprime a₂ m₂) (hm1 : 0 < m₁) (hm2 : 0 < m₂) :
    ∃ q : ℕ, B < q ∧ q.Prime ∧ q ≡ a₁ [MOD m₁] ∧ q ≡ a₂ [MOD m₂] := by
  let cr := Nat.chineseRemainder hcop a₁ a₂
  have hcr1 : cr.val ≡ a₁ [MOD m₁] := cr.property.1
  have hcr2 : cr.val ≡ a₂ [MOD m₂] := cr.property.2
  have hcop1 : Nat.Coprime cr.val m₁ := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hcr1, ← Nat.gcd_rec, Nat.gcd_comm]
    exact h1
  have hcop2 : Nat.Coprime cr.val m₂ := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hcr2, ← Nat.gcd_rec, Nat.gcd_comm]
    exact h2
  have hcop12 : Nat.Coprime cr.val (m₁ * m₂) := hcop1.mul_right hcop2
  have hm12 : m₁ * m₂ ≠ 0 := (Nat.mul_pos hm1 hm2).ne'
  obtain ⟨q, hqB, hqprime, hqmod⟩ := Nat.forall_exists_prime_gt_and_modEq B hm12 hcop12
  refine ⟨q, hqB, hqprime, ?_, ?_⟩
  · exact (hqmod.of_dvd (dvd_mul_right m₁ m₂)).trans hcr1
  · exact (hqmod.of_dvd (dvd_mul_left m₂ m₁)).trans hcr2

private lemma exists_sq_add_dvd_prime {q : ℕ} (hq : q.Prime) (m : ℕ) (hqm : ¬ q ∣ m)
    (hJ : jacobiSym (-(m : ℤ)) q = 1) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + (m : ℤ) := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hleg : legendreSym q (-(m : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact hJ
  have hne : ((-(m : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have h0' : ((m : ℕ) : ZMod q) = 0 := by
      simpa using neg_eq_zero.mp (by simpa using h0)
    exact hqm ((ZMod.natCast_eq_zero_iff m q).mp h0')
  have hsq : IsSquare ((-(m : ℤ) : ℤ) : ZMod q) := (legendreSym.eq_one_iff q hne).mp hleg
  obtain ⟨r, hr⟩ := hsq
  refine ⟨(r.val : ℤ), ?_⟩
  have hz : (((r.val : ℤ) ^ 2 + (m : ℤ) : ℤ) : ZMod q) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hr]
    push_cast
    ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz

private lemma exists_dtsb (m : ℕ) (hm3 : 3 ≤ m) (h4 : ¬ 4 ∣ m) (h8 : m % 8 ≠ 7) :
    ∃ (d : ℕ) (t s b : ℤ), 0 < d ∧ Nat.Coprime d m ∧
      ((d : ℤ) ∣ b ^ 2 + (m : ℤ)) ∧ ((m : ℤ) ∣ t ^ 2 + (d : ℤ)) ∧
      ((m : ℤ) ∣ t * s - 1) := by
  have hm8_cases : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6 := by omega
  rcases hm8_cases with hr | hr | hr | hr | hr
  · -- Case m % 8 = 1
    have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
    have hcop4m : Nat.Coprime 4 m := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact (Nat.coprime_two_left.mpr hm_odd).pow_left 2
    have hcop_mm1 : Nat.Coprime (m - 1) m := by
      have h1 : m - 1 + 1 = m := by omega
      have : Nat.Coprime (m - 1) (m - 1 + 1) := by
        simpa [Nat.coprime_self_add_right] using (Nat.coprime_one_right (m - 1))
      rwa [h1] at this
    obtain ⟨q, hqm_gt, hqprime, hq4, hqm⟩ :=
      exists_prime_crt 1 4 (m - 1) m m hcop4m (by decide) hcop_mm1 (by decide) (by omega)
    have hq4' : q % 4 = 1 := by simpa [Nat.ModEq] using hq4
    have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
    have hndvd : ¬ q ∣ m := fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega
    have hcop_qm : Nat.Coprime q m := hqprime.coprime_iff_not_dvd.mpr hndvd
    have hJ : jacobiSym (-(m : ℤ)) q = 1 := by
      rw [show -(m : ℤ) = (-1) * (m : ℤ) by ring, jacobiSym.mul_left,
        jacobiSym.at_neg_one hq_odd, ZMod.χ₄_nat_mod_four, hq4',
        jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hq4']
      have hmod : ((q : ℤ) % (m : ℕ)) = ((-1 : ℤ) % (m : ℕ)) := by
        have hqm' : q % m = m - 1 := by
          have : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
          simpa [Nat.ModEq, this] using hqm
        have h1 : (q : ℤ) % (m : ℤ) = ((m - 1 : ℕ) : ℤ) := by exact_mod_cast hqm'
        have h2 : (-1 : ℤ) % (m : ℤ) = ((m - 1 : ℕ) : ℤ) := by
          have hmpos : (0 : ℤ) < m := by omega
          rw [show (-1 : ℤ) = (-1) * (m : ℤ) + ((m - 1 : ℕ) : ℤ) by omega]
          rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [h1, h2]
      rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hm_odd, ZMod.χ₄_nat_mod_four m]
      have hm4 : m % 4 = 1 := by omega
      rw [hm4]
      decide
    obtain ⟨b, hb⟩ := exists_sq_add_dvd_prime hqprime m hndvd hJ
    refine ⟨q, 1, 1, b, hqprime.pos, hcop_qm, hb, ?_, by simp⟩
    have hqm' : q % m = m - 1 := by
      have : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
      simpa [Nat.ModEq, this] using hqm
    have hdiv : m ∣ 1 + q :=
      ⟨q / m + 1, by have := Nat.div_add_mod q m; rw [hqm'] at this; rw [mul_add, mul_one]; omega⟩
    exact_mod_cast hdiv
  · -- Case m % 8 = 2
    let k := m / 2
    have hmk : m = 2 * k := by omega
    have hk3 : 3 ≤ k := by omega
    have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
    have hcop8k : Nat.Coprime 8 k := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
      exact (Nat.coprime_two_left.mpr hk_odd).pow_left 3
    have hcop_kk1 : Nat.Coprime (k - 1) k := by
      have h1 : k - 1 + 1 = k := by omega
      have : Nat.Coprime (k - 1) (k - 1 + 1) := by
        simpa [Nat.coprime_self_add_right] using (Nat.coprime_one_right (k - 1))
      rwa [h1] at this
    obtain ⟨q, hqm_gt, hqprime, hq8, hqk⟩ :=
      exists_prime_crt 1 8 (k - 1) k m hcop8k (by decide) hcop_kk1 (by decide) (by omega)
    have hq8' : q % 8 = 1 := by simpa [Nat.ModEq] using hq8
    have hq4' : q % 4 = 1 := by omega
    have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
    have hndvd : ¬ q ∣ m := fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega
    have hcop_qm : Nat.Coprime q m := hqprime.coprime_iff_not_dvd.mpr hndvd
    have hJ : jacobiSym (-(m : ℤ)) q = 1 := by
      have hm_eq : -(m : ℤ) = (-1) * 2 * (k : ℤ) := by omega
      rw [hm_eq, jacobiSym.mul_left, jacobiSym.mul_left,
        jacobiSym.at_neg_one hq_odd, jacobiSym.at_two hq_odd,
        ZMod.χ₄_nat_mod_four, ZMod.χ₈_nat_mod_eight, hq4', hq8',
        jacobiSym.quadratic_reciprocity_one_mod_four' hk_odd hq4']
      have hmod : ((q : ℤ) % (k : ℕ)) = ((-1 : ℤ) % (k : ℕ)) := by
        have hqk' : q % k = k - 1 := by
          have : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
          simpa [Nat.ModEq, this] using hqk
        have h1 : (q : ℤ) % (k : ℤ) = ((k - 1 : ℕ) : ℤ) := by exact_mod_cast hqk'
        have h2 : (-1 : ℤ) % (k : ℤ) = ((k - 1 : ℕ) : ℤ) := by
          rw [show (-1 : ℤ) = (-1) * (k : ℤ) + ((k - 1 : ℕ) : ℤ) by omega]
          rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [h1, h2]
      rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hk_odd, ZMod.χ₄_nat_mod_four k]
      have hk4 : k % 4 = 1 := by omega
      rw [hk4]
      decide
    obtain ⟨b, hb⟩ := exists_sq_add_dvd_prime hqprime m hndvd hJ
    refine ⟨q, 1, 1, b, hqprime.pos, hcop_qm, hb, ?_, by simp⟩
    have hqk' : q % k = k - 1 := by
      have : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
      simpa [Nat.ModEq, this] using hqk
    have hk_dvd : k ∣ 1 + q :=
      ⟨q / k + 1, by have := Nat.div_add_mod q k; rw [hqk'] at this; rw [mul_add, mul_one]; omega⟩
    have h2_dvd : 2 ∣ 1 + q := by omega
    have hm_dvd : m ∣ 1 + q := by
      rw [hmk]
      exact (Nat.coprime_two_left.mpr hk_odd).mul_dvd_of_dvd_of_dvd h2_dvd hk_dvd
    exact_mod_cast hm_dvd
  · -- Case m % 8 = 3
    have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
    have hcop4m : Nat.Coprime 4 m := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact (Nat.coprime_two_left.mpr hm_odd).pow_left 2
    have hcop_mm2 : Nat.Coprime (m - 2) m := by
      have h1 : m - 2 + 2 = m := by omega
      have h2m : Nat.Coprime (m - 2) 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
      have : Nat.Coprime (m - 2) (m - 2 + 2) := by
        simpa [Nat.coprime_self_add_right] using h2m
      rwa [h1] at this
    obtain ⟨q, hqm_gt, hqprime, hq4, hqm⟩ :=
      exists_prime_crt 1 4 (m - 2) m m hcop4m (by decide) hcop_mm2 (by decide) (by omega)
    have hq4' : q % 4 = 1 := by simpa [Nat.ModEq] using hq4
    have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
    have hndvd : ¬ q ∣ m := fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega
    have hcop_qm : Nat.Coprime q m := hqprime.coprime_iff_not_dvd.mpr hndvd
    have hcop_2qm : Nat.Coprime (2 * q) m :=
      (Nat.coprime_two_left.mpr hm_odd).mul_left hcop_qm
    have hJ : jacobiSym (-(m : ℤ)) q = 1 := by
      rw [show -(m : ℤ) = (-1) * (m : ℤ) by ring, jacobiSym.mul_left,
        jacobiSym.at_neg_one hq_odd, ZMod.χ₄_nat_mod_four, hq4',
        jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hq4']
      have hmod : ((q : ℤ) % (m : ℕ)) = ((-2 : ℤ) % (m : ℕ)) := by
        have hqm' : q % m = m - 2 := by
          have : (m - 2) % m = m - 2 := Nat.mod_eq_of_lt (by omega)
          simpa [Nat.ModEq, this] using hqm
        have h1 : (q : ℤ) % (m : ℤ) = ((m - 2 : ℕ) : ℤ) := by exact_mod_cast hqm'
        have h2 : (-2 : ℤ) % (m : ℤ) = ((m - 2 : ℕ) : ℤ) := by
          rw [show (-2 : ℤ) = (-1) * (m : ℤ) + ((m - 2 : ℕ) : ℤ) by omega]
          rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [h1, h2]
      rw [jacobiSym.mod_left' hmod, show (-2 : ℤ) = (-1) * 2 by norm_num, jacobiSym.mul_left,
        jacobiSym.at_neg_one hm_odd, jacobiSym.at_two hm_odd,
        ZMod.χ₄_nat_mod_four m, ZMod.χ₈_nat_mod_eight m, hr]
      have hm4 : m % 4 = 3 := by omega
      rw [hm4]
      decide
    obtain ⟨b₀, hb₀⟩ := exists_sq_add_dvd_prime hqprime m hndvd hJ
    -- Adjust parity of b so b is odd (hence 2 ∣ b^2 + m)
    let b : ℤ := if b₀ % 2 = 0 then b₀ + (q : ℤ) else b₀
    have hb_q : (q : ℤ) ∣ b ^ 2 + (m : ℤ) := by
      by_cases hpar : b₀ % 2 = 0
      · simp only [b, hpar, ↓reduceIte]
        have : (b₀ + (q : ℤ)) ^ 2 + (m : ℤ) = (b₀ ^ 2 + (m : ℤ)) + (q : ℤ) * (2 * b₀ + (q : ℤ)) := by
          ring
        rw [this]
        exact dvd_add hb₀ (dvd_mul_right _ _)
      · simp only [b, hpar, ↓reduceIte]
        exact hb₀
    have hb_2 : (2 : ℤ) ∣ b ^ 2 + (m : ℤ) := by
      have hb_odd : b % 2 = 1 := by
        by_cases hpar : b₀ % 2 = 0
        · simp only [b, hpar, ↓reduceIte]; omega
        · simp only [b, hpar, ↓reduceIte]; omega
      have hsq : (b ^ 2) % 2 = 1 := by
        rw [sq, Int.mul_emod, hb_odd]; norm_num
      have hm2 : (m : ℤ) % 2 = 1 := by omega
      omega
    have hcop2q : IsCoprime (2 : ℤ) (q : ℤ) :=
      (Nat.coprime_two_left.mpr hq_odd).isCoprime
    have hb_2q : ((2 * q : ℕ) : ℤ) ∣ b ^ 2 + (m : ℤ) := by
      push_cast
      exact hcop2q.mul_dvd hb_2 hb_q
    refine ⟨2 * q, 2, (((m + 1) / 2 : ℕ) : ℤ), b, by omega, hcop_2qm, hb_2q, ?_, ?_⟩
    · have hqm' : q % m = m - 2 := by
        have : (m - 2) % m = m - 2 := Nat.mod_eq_of_lt (by omega)
        simpa [Nat.ModEq, this] using hqm
      have hdiv : m ∣ 4 + 2 * q :=
        ⟨2 * (q / m) + 2, by
          have := Nat.div_add_mod q m
          rw [hqm'] at this
          have hmul : m * (2 * (q / m) + 2) = 2 * (m * (q / m)) + 2 * m := by ring
          omega⟩
      have hcast : (2 : ℤ) ^ 2 + ((2 * q : ℕ) : ℤ) = ((4 + 2 * q : ℕ) : ℤ) := by push_cast; ring
      rw [hcast]
      exact_mod_cast hdiv
    · have hts : (2 : ℤ) * (((m + 1) / 2 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [hts]
  · -- Case m % 8 = 5
    have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
    have hcop4m : Nat.Coprime 4 m := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact (Nat.coprime_two_left.mpr hm_odd).pow_left 2
    have hcop_mm1 : Nat.Coprime (m - 1) m := by
      have h1 : m - 1 + 1 = m := by omega
      have : Nat.Coprime (m - 1) (m - 1 + 1) := by
        simpa [Nat.coprime_self_add_right] using (Nat.coprime_one_right (m - 1))
      rwa [h1] at this
    obtain ⟨q, hqm_gt, hqprime, hq4, hqm⟩ :=
      exists_prime_crt 1 4 (m - 1) m m hcop4m (by decide) hcop_mm1 (by decide) (by omega)
    have hq4' : q % 4 = 1 := by simpa [Nat.ModEq] using hq4
    have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
    have hndvd : ¬ q ∣ m := fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega
    have hcop_qm : Nat.Coprime q m := hqprime.coprime_iff_not_dvd.mpr hndvd
    have hJ : jacobiSym (-(m : ℤ)) q = 1 := by
      rw [show -(m : ℤ) = (-1) * (m : ℤ) by ring, jacobiSym.mul_left,
        jacobiSym.at_neg_one hq_odd, ZMod.χ₄_nat_mod_four, hq4',
        jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hq4']
      have hmod : ((q : ℤ) % (m : ℕ)) = ((-1 : ℤ) % (m : ℕ)) := by
        have hqm' : q % m = m - 1 := by
          have : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
          simpa [Nat.ModEq, this] using hqm
        have h1 : (q : ℤ) % (m : ℤ) = ((m - 1 : ℕ) : ℤ) := by exact_mod_cast hqm'
        have h2 : (-1 : ℤ) % (m : ℤ) = ((m - 1 : ℕ) : ℤ) := by
          rw [show (-1 : ℤ) = (-1) * (m : ℤ) + ((m - 1 : ℕ) : ℤ) by omega]
          rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [h1, h2]
      rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hm_odd, ZMod.χ₄_nat_mod_four m]
      have hm4 : m % 4 = 1 := by omega
      rw [hm4]
      decide
    obtain ⟨b, hb⟩ := exists_sq_add_dvd_prime hqprime m hndvd hJ
    refine ⟨q, 1, 1, b, hqprime.pos, hcop_qm, hb, ?_, by simp⟩
    have hqm' : q % m = m - 1 := by
      have : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
      simpa [Nat.ModEq, this] using hqm
    have hdiv : m ∣ 1 + q :=
      ⟨q / m + 1, by have := Nat.div_add_mod q m; rw [hqm'] at this; rw [mul_add, mul_one]; omega⟩
    exact_mod_cast hdiv
  · -- Case m % 8 = 6
    let k := m / 2
    have hmk : m = 2 * k := by omega
    have hk3 : 3 ≤ k := by omega
    have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
    have hcop8k : Nat.Coprime 8 k := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
      exact (Nat.coprime_two_left.mpr hk_odd).pow_left 3
    have hcop_kk1 : Nat.Coprime (k - 1) k := by
      have h1 : k - 1 + 1 = k := by omega
      have : Nat.Coprime (k - 1) (k - 1 + 1) := by
        simpa [Nat.coprime_self_add_right] using (Nat.coprime_one_right (k - 1))
      rwa [h1] at this
    obtain ⟨q, hqm_gt, hqprime, hq8, hqk⟩ :=
      exists_prime_crt 5 8 (k - 1) k m hcop8k (by decide) hcop_kk1 (by decide) (by omega)
    have hq8' : q % 8 = 5 := by simpa [Nat.ModEq] using hq8
    have hq4' : q % 4 = 1 := by omega
    have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
    have hndvd : ¬ q ∣ m := fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega
    have hcop_qm : Nat.Coprime q m := hqprime.coprime_iff_not_dvd.mpr hndvd
    have hJ : jacobiSym (-(m : ℤ)) q = 1 := by
      have hm_eq : -(m : ℤ) = (-1) * 2 * (k : ℤ) := by omega
      rw [hm_eq, jacobiSym.mul_left, jacobiSym.mul_left,
        jacobiSym.at_neg_one hq_odd, jacobiSym.at_two hq_odd,
        ZMod.χ₄_nat_mod_four, ZMod.χ₈_nat_mod_eight, hq4', hq8',
        jacobiSym.quadratic_reciprocity_one_mod_four' hk_odd hq4']
      have hmod : ((q : ℤ) % (k : ℕ)) = ((-1 : ℤ) % (k : ℕ)) := by
        have hqk' : q % k = k - 1 := by
          have : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
          simpa [Nat.ModEq, this] using hqk
        have h1 : (q : ℤ) % (k : ℤ) = ((k - 1 : ℕ) : ℤ) := by exact_mod_cast hqk'
        have h2 : (-1 : ℤ) % (k : ℤ) = ((k - 1 : ℕ) : ℤ) := by
          rw [show (-1 : ℤ) = (-1) * (k : ℤ) + ((k - 1 : ℕ) : ℤ) by omega]
          rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [h1, h2]
      rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hk_odd, ZMod.χ₄_nat_mod_four k]
      have hk4 : k % 4 = 3 := by omega
      rw [hk4]
      decide
    obtain ⟨b, hb⟩ := exists_sq_add_dvd_prime hqprime m hndvd hJ
    refine ⟨q, 1, 1, b, hqprime.pos, hcop_qm, hb, ?_, by simp⟩
    have hqk' : q % k = k - 1 := by
      have : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
      simpa [Nat.ModEq, this] using hqk
    have hk_dvd : k ∣ 1 + q :=
      ⟨q / k + 1, by have := Nat.div_add_mod q k; rw [hqk'] at this; rw [mul_add, mul_one]; omega⟩
    have h2_dvd : 2 ∣ 1 + q := by omega
    have hm_dvd : m ∣ 1 + q := by
      rw [hmk]
      exact (Nat.coprime_two_left.mpr hk_odd).mul_dvd_of_dvd_of_dvd h2_dvd hk_dvd
    exact_mod_cast hm_dvd

/-! ### Part 2: Elementary `SL₂(ℤ)` / `SL₃(ℤ)` Bézout extension and 2D Gauss reduction -/

private lemma bezout_sl2 (x y : ℤ) (hxy : Int.gcd x y = 1) :
    ∃ r s : ℤ, x * s - y * r = 1 := by
  have h := Int.gcd_eq_gcd_ab x y
  rw [hxy] at h
  push_cast at h
  refine ⟨-Int.gcdB x y, Int.gcdA x y, ?_⟩
  linarith

private lemma bezout_extend_sl3 (c : Fin 3 → ℤ) (hc : ∃ d : Fin 3 → ℤ,
    c 0 * d 0 + c 1 * d 1 + c 2 * d 2 = 1) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℤ, U.det = 1 ∧
      U 0 0 = c 0 ∧ U 1 0 = c 1 ∧ U 2 0 = c 2 := by
  obtain ⟨d, hd⟩ := hc
  by_cases hg0 : Int.gcd (c 0) (c 1) = 0
  · have hc0 : c 0 = 0 := by
      have := Int.gcd_eq_zero_iff.mp hg0; exact this.1
    have hc1 : c 1 = 0 := by
      have := Int.gcd_eq_zero_iff.mp hg0; exact this.2
    rw [hc0, hc1] at hd
    have hc2_cases : c 2 = 1 ∨ c 2 = -1 := by
      have h1 : c 2 * d 2 = 1 := by linarith
      exact Int.eq_one_or_neg_one_of_mul_eq_one h1
    rcases hc2_cases with h2 | h2
    · refine ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], ?_, by simp [hc0], by simp [hc1], by simp [h2]⟩
      decide
    · refine ⟨!![0, 1, 0; 0, 0, -1; -1, 0, 0], ?_, by simp [hc0], by simp [hc1], by simp [h2]⟩
      decide
  · set g : ℤ := (Int.gcd (c 0) (c 1) : ℤ)
    have hg_pos : 0 < g := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hg0)
    have hdiv0 : g ∣ c 0 := Int.gcd_dvd_left (c 0) (c 1)
    have hdiv1 : g ∣ c 1 := Int.gcd_dvd_right (c 0) (c 1)
    obtain ⟨p, hp⟩ := hdiv0
    obtain ⟨q, hq⟩ := hdiv1
    have hpq_gcd : Int.gcd p q = 1 := by
      have h1 : Int.gcd (g * p) (g * q) = Int.gcd (c 0) (c 1) := by rw [← hp, ← hq]
      have h2 : Int.gcd (g * p) (g * q) = g.natAbs * Int.gcd p q := by
        rw [Int.gcd, Int.gcd, Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_left]
      have h3 : g.natAbs = Int.gcd (c 0) (c 1) := by simp [g]
      rw [h2, h3] at h1
      have hpos : 0 < Int.gcd (c 0) (c 1) := Nat.pos_of_ne_zero hg0
      exact Nat.eq_of_mul_eq_mul_left hpos (by omega)
    obtain ⟨r, s, hrs⟩ := bezout_sl2 p q hpq_gcd
    -- Now gcd(g, c 2) = 1 because g | c 0, g | c 1 and c 0 * d 0 + c 1 * d 1 + c 2 * d 2 = 1
    have hgc2_gcd : Int.gcd g (c 2) = 1 := by
      have hlin : g * (p * d 0 + q * d 1) + c 2 * d 2 = 1 := by
        rw [hp, hq] at hd; linarith
      have hdvd : (Int.gcd g (c 2) : ℤ) ∣ 1 := by
        have h1 : (Int.gcd g (c 2) : ℤ) ∣ g := Int.gcd_dvd_left g (c 2)
        have h2 : (Int.gcd g (c 2) : ℤ) ∣ c 2 := Int.gcd_dvd_right g (c 2)
        rw [← hlin]
        exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
      exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd)
    obtain ⟨u, v, huv⟩ := bezout_sl2 g (c 2) hgc2_gcd
    let U₁ : Matrix (Fin 3) (Fin 3) ℤ := !![p, r, 0; q, s, 0; 0, 0, 1]
    let U₂ : Matrix (Fin 3) (Fin 3) ℤ := !![g, 0, u; 0, 1, 0; c 2, 0, v]
    refine ⟨U₁ * U₂, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.det_mul]
      have hd1 : U₁.det = 1 := by
        simp [U₁, Matrix.det_fin_three]; linarith
      have hd2 : U₂.det = 1 := by
        simp [U₂, Matrix.det_fin_three]; linarith
      rw [hd1, hd2, mul_one]
    · simp [U₁, U₂, Matrix.mul_apply, Fin.sum_univ_three]
      linarith [hp]
    · simp [U₁, U₂, Matrix.mul_apply, Fin.sum_univ_three]
      linarith [hq]
    · simp [U₁, U₂, Matrix.mul_apply, Fin.sum_univ_three]

private lemma gauss_reduce_2d (A B C : ℤ) (hA : 0 < A) (hdet : A * C - B ^ 2 = 1) :
    ∃ (p q r s : ℤ),
      A * p ^ 2 + 2 * B * p * q + C * q ^ 2 = 1 ∧
      A * r ^ 2 + 2 * B * r * s + C * s ^ 2 = 1 ∧
      A * p * r + B * (p * s + q * r) + C * q * s = 0 := by
  have hQ_pos : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → 0 < A * x ^ 2 + 2 * B * x * y + C * y ^ 2 := by
    intro x y hxy
    have hmul : A * (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) = (A * x + B * y) ^ 2 + y ^ 2 := by
      have : A * C = B ^ 2 + 1 := by linarith
      nlinarith
    have hpos_rhs : 0 < (A * x + B * y) ^ 2 + y ^ 2 := by
      have hsq1 : 0 ≤ (A * x + B * y) ^ 2 := sq_nonneg _
      rcases hxy with hx | hy
      · by_cases hy0 : y = 0
        · subst hy0
          have hAx : A * x ≠ 0 := mul_ne_zero hA.ne' hx
          have hpos : 0 < (A * x) ^ 2 := sq_pos_of_ne_zero hAx
          linarith
        · have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy0
          linarith
      · have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
        linarith
    nlinarith
  let P : ℕ → Prop := fun n => 0 < n ∧ ∃ x y : ℤ, A * x ^ 2 + 2 * B * x * y + C * y ^ 2 = (n : ℤ)
  have hP_ex : ∃ n, P n := by
    refine ⟨A.toNat, by omega, 1, 0, ?_⟩
    have hto : (A.toNat : ℤ) = A := Int.toNat_of_nonneg hA.le
    rw [hto]; ring
  classical
  let a : ℕ := Nat.find hP_ex
  have ha_spec : P a := Nat.find_spec hP_ex
  have ha_min : ∀ n < a, ¬ P n := fun n hn => Nat.find_min hP_ex hn
  obtain ⟨ha_pos, p, q, hpq⟩ := ha_spec
  -- gcd(p, q) = 1
  have hpq_gcd : Int.gcd p q = 1 := by
    set g := Int.gcd p q
    have hg_pos : 0 < g := by
      by_contra h0
      have hg0 : g = 0 := by omega
      have ⟨hp0, hq0⟩ := Int.gcd_eq_zero_iff.mp hg0
      rw [hp0, hq0] at hpq
      omega
    by_contra hne1
    have hg2 : 2 ≤ g := by omega
    obtain ⟨p', hp'⟩ := Int.gcd_dvd_left p q
    obtain ⟨q', hq'⟩ := Int.gcd_dvd_right p q
    change p = (g : ℤ) * p' at hp'
    change q = (g : ℤ) * q' at hq'
    have hne : p' ≠ 0 ∨ q' ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [h0.1, mul_zero] at hp'
      rw [h0.2, mul_zero] at hq'
      rw [hp', hq'] at hpq
      omega
    have hval_pos : 0 < A * p' ^ 2 + 2 * B * p' * q' + C * q' ^ 2 := hQ_pos p' q' hne
    have hscale : (g : ℤ) ^ 2 * (A * p' ^ 2 + 2 * B * p' * q' + C * q' ^ 2) = (a : ℤ) := by
      calc (g : ℤ) ^ 2 * (A * p' ^ 2 + 2 * B * p' * q' + C * q' ^ 2)
          = A * ((g : ℤ) * p') ^ 2 + 2 * B * ((g : ℤ) * p') * ((g : ℤ) * q') +
              C * ((g : ℤ) * q') ^ 2 := by ring
        _ = A * p ^ 2 + 2 * B * p * q + C * q ^ 2 := by rw [← hp', ← hq']
        _ = (a : ℤ) := hpq
    set n' := (A * p' ^ 2 + 2 * B * p' * q' + C * q' ^ 2).toNat
    have hn'_eq : (n' : ℤ) = A * p' ^ 2 + 2 * B * p' * q' + C * q' ^ 2 :=
      Int.toNat_of_nonneg hval_pos.le
    have hn'_lt : n' < a := by
      have hg2Z : (2 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg2
      have hg2' : (4 : ℤ) ≤ (g : ℤ) ^ 2 := by nlinarith
      have hltZ : (n' : ℤ) < (a : ℤ) := by nlinarith
      exact_mod_cast hltZ
    exact ha_min n' hn'_lt ⟨by omega, p', q', hn'_eq.symm⟩
  obtain ⟨r₀, s₀, hrs₀⟩ := bezout_sl2 p q hpq_gcd
  set b₀ : ℤ := A * p * r₀ + B * (p * s₀ + q * r₀) + C * q * s₀
  set c₀ : ℤ := A * r₀ ^ 2 + 2 * B * r₀ * s₀ + C * s₀ ^ 2
  have hdet0 : (a : ℤ) * c₀ - b₀ ^ 2 = 1 := by
    have hident : (A * p ^ 2 + 2 * B * p * q + C * q ^ 2) * c₀ - b₀ ^ 2 =
        (p * s₀ - q * r₀) ^ 2 * (A * C - B ^ 2) := by
      dsimp only [b₀, c₀]; ring
    rw [hpq, hrs₀, hdet] at hident
    linarith
  -- Shift (r₀, s₀) by k * (p, q) so |2 * b'| ≤ a
  set k : ℤ := (2 * b₀ + (a : ℤ)) / (2 * (a : ℤ))
  set r : ℤ := r₀ - k * p
  set s : ℤ := s₀ - k * q
  set b' : ℤ := A * p * r + B * (p * s + q * r) + C * q * s
  set c' : ℤ := A * r ^ 2 + 2 * B * r * s + C * s ^ 2
  have hb'_eq : b' = b₀ - k * (a : ℤ) := by
    have : b' = b₀ - k * (A * p ^ 2 + 2 * B * p * q + C * q ^ 2) := by
      dsimp only [b', b₀, r, s]; ring
    rw [this, hpq]
  have hdet' : (a : ℤ) * c' - b' ^ 2 = 1 := by
    have hrs' : p * s - q * r = 1 := by
      have : p * s - q * r = p * s₀ - q * r₀ := by dsimp only [r, s]; ring
      rw [this, hrs₀]
    have hident : (A * p ^ 2 + 2 * B * p * q + C * q ^ 2) * c' - b' ^ 2 =
        (p * s - q * r) ^ 2 * (A * C - B ^ 2) := by
      dsimp only [b', c']; ring
    rw [hpq, hrs', hdet] at hident
    linarith
  have h2b_le : 4 * b' ^ 2 ≤ (a : ℤ) ^ 2 := by
    have h2a_pos : (0 : ℤ) < 2 * (a : ℤ) := by omega
    have hmod_nonneg : 0 ≤ (2 * b₀ + (a : ℤ)) % (2 * (a : ℤ)) :=
      Int.emod_nonneg _ h2a_pos.ne'
    have hmod_lt : (2 * b₀ + (a : ℤ)) % (2 * (a : ℤ)) < 2 * (a : ℤ) :=
      Int.emod_lt_of_pos _ h2a_pos
    have hdiv_eq : 2 * b₀ + (a : ℤ) = (2 * (a : ℤ)) * k + (2 * b₀ + (a : ℤ)) % (2 * (a : ℤ)) :=
      (Int.mul_ediv_add_emod _ _).symm
    have h2b' : 2 * b' = (2 * b₀ + (a : ℤ)) % (2 * (a : ℤ)) - (a : ℤ) := by
      rw [hb'_eq]; linarith
    have hlo : -(a : ℤ) ≤ 2 * b' := by linarith
    have hhi : 2 * b' ≤ (a : ℤ) := by linarith
    have hsq_le : (2 * b') ^ 2 ≤ (a : ℤ) ^ 2 := by
      have h1 : 0 ≤ ((a : ℤ) - 2 * b') * ((a : ℤ) + 2 * b') :=
        mul_nonneg (by linarith) (by linarith)
      linarith [show ((a : ℤ) - 2 * b') * ((a : ℤ) + 2 * b') = (a : ℤ) ^ 2 - (2 * b') ^ 2 by ring]
    linarith [show (2 * b') ^ 2 = 4 * b' ^ 2 by ring]
  have hc'_pos : 0 < c' := by
    have h1 : 0 < (a : ℤ) * c' := by linarith [hdet', sq_nonneg b']
    exact pos_of_mul_pos_right h1 (by omega : (0 : ℤ) ≤ (a : ℤ))
  have hc'_ge : (a : ℤ) ≤ c' := by
    by_contra hlt
    push Not at hlt
    set nc := c'.toNat
    have hnc_eq : (nc : ℤ) = c' := Int.toNat_of_nonneg hc'_pos.le
    exact ha_min nc (by omega) ⟨by omega, r, s, hnc_eq.symm⟩
  have ha_ge1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha_pos
  have h3a : 3 * (a : ℤ) ^ 2 ≤ 4 := by
    have h4det : 4 * (a : ℤ) * c' - 4 * b' ^ 2 = 4 := by linarith [hdet']
    have h4ac : 4 * (a : ℤ) ^ 2 ≤ 4 * (a : ℤ) * c' := by
      have hmul := mul_le_mul_of_nonneg_left hc'_ge (by omega : (0 : ℤ) ≤ 4 * (a : ℤ))
      linarith [show 4 * (a : ℤ) * (a : ℤ) = 4 * (a : ℤ) ^ 2 by ring]
    linarith [h4det, h4ac, h2b_le]
  have ha1 : (a : ℤ) = 1 := by
    by_contra hne
    have ha2 : (2 : ℤ) ≤ (a : ℤ) := by omega
    have hsq4 : (4 : ℤ) ≤ (a : ℤ) ^ 2 := by
      have := mul_le_mul ha2 ha2 (by omega) (by omega)
      linarith [show (a : ℤ) * (a : ℤ) = (a : ℤ) ^ 2 by ring]
    omega
  have hb0' : b' = 0 := by
    have hb2 : 4 * b' ^ 2 ≤ 1 := by rw [ha1] at h2b_le; linarith
    have : b' ^ 2 = 0 := by
      have := sq_nonneg b'
      omega
    exact sq_eq_zero_iff.mp this
  have hc1' : c' = 1 := by
    rw [ha1, hb0'] at hdet'
    linarith
  exact ⟨p, q, r, s, by rw [hpq, ha1], hc1', hb0'⟩

/-! ### Part 3: 3D Minkowski theorem for an integral unimodular lattice in `ℝ^3` -/

private lemma exists_unit_of_unimodular_integral_3d
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hdet : |((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).det v| = 1)
    (hint : ∀ i j : Fin 3, ∃ z : ℤ, ⟪v i, v j⟫_ℝ = (z : ℝ)) :
    ∃ c : Fin 3 → ℤ, ⟪∑ i, (c i : ℝ) • v i, ∑ i, (c i : ℝ) • v i⟫_ℝ = 1 := by
  let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet_ne : b₀.det v ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdet; norm_num at hdet
  obtain ⟨hli, hspan_eq⟩ := (b₀.is_basis_iff_det).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  let b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := Module.Basis.mk hli hspan_eq.ge
  have hb_eq : ∀ i, b i = v i := fun i => Module.Basis.mk_apply hli hspan_eq.ge i
  let L : AddSubgroup (EuclideanSpace ℝ (Fin 3)) :=
    (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have : Countable L := by
    let f : (Fin 3 → ℤ) → L := fun c =>
      ⟨∑ i, c i • b i, Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ (c i) (Submodule.subset_span (Set.mem_range_self i))⟩
    have hf_surj : Function.Surjective f := by
      rintro ⟨x, hx⟩
      rw [Submodule.mem_toAddSubgroup, Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, rfl⟩ := hx
      exact ⟨c, rfl⟩
    exact hf_surj.countable
  have hfund : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) volume :=
    ZSpan.isAddFundamentalDomain' b volume
  have hvol_b₀ : volume (ZSpan.fundamentalDomain b₀) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b₀ volume)]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).volume_parallelepiped
  have hdet_b : |b₀.det b| = 1 := by
    have : (b : Fin 3 → EuclideanSpace ℝ (Fin 3)) = v := funext hb_eq
    rw [this]
    exact hdet
  have hvol_b : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.measure_fundamentalDomain b volume b₀, hdet_b, ENNReal.ofReal_one, hvol_b₀, mul_one]
  -- Open ball of radius √2
  let s : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (Real.sqrt 2)
  have h_symm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simp only [s, Metric.mem_ball, dist_zero_right, norm_neg] at hx ⊢
    exact hx
  have h_conv : Convex ℝ s := convex_ball 0 (Real.sqrt 2)
  have h_vol_lt :
      volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) <
        volume s := by
    rw [hvol_b, one_mul, finrank_euclideanSpace_fin,
      EuclideanSpace.volume_ball_fin_three 0 (Real.sqrt 2)]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8]
    have hs2_pos : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    rw [← ENNReal.ofReal_pow hs2_pos, ← ENNReal.ofReal_mul (pow_nonneg hs2_pos 3)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq2_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpow : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
      calc (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
        _ = 2 * Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num)]
    rw [hpow]
    nlinarith
  obtain ⟨⟨x, hxL⟩, hx_ne, hx_mem⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund h_symm h_conv h_vol_lt
  have hx_ne0 : x ≠ 0 := fun h0 => hx_ne (Subtype.ext h0)
  rw [Submodule.mem_toAddSubgroup, Submodule.mem_span_range_iff_exists_fun] at hxL
  obtain ⟨c, hcx⟩ := hxL
  have hx_eq : x = ∑ i, (c i : ℝ) • v i := by
    rw [← hcx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb_eq i, ← Int.cast_smul_eq_zsmul ℝ]
  have hnorm_lt : ‖x‖ < Real.sqrt 2 := by
    simpa [s, Metric.mem_ball, dist_zero_right] using hx_mem
  have hnorm_sq_pos : 0 < ⟪x, x⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx_ne0)
  have hnorm_sq_lt : ⟪x, x⟫_ℝ < 2 := by
    rw [real_inner_self_eq_norm_sq]
    have h1 : ‖x‖ ^ 2 < (Real.sqrt 2) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg x]) hnorm_lt
    rwa [Real.sq_sqrt (by norm_num)] at h1
  -- Show ⟪x, x⟫_ℝ is an integer
  choose g hg using hint
  have hxx_int : ⟪x, x⟫_ℝ = ((∑ i : Fin 3, ∑ j : Fin 3, c i * c j * g i j : ℤ) : ℝ) := by
    rw [hx_eq, sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, inner_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, hg i j]
    ring
  set n : ℤ := ∑ i : Fin 3, ∑ j : Fin 3, c i * c j * g i j
  have hn_pos : (0 : ℤ) < n := by exact_mod_cast (hxx_int ▸ hnorm_sq_pos)
  have hn_lt : n < 2 := by exact_mod_cast (hxx_int ▸ hnorm_sq_lt)
  have hn_eq : n = 1 := by omega
  refine ⟨c, ?_⟩
  rw [← hx_eq, hxx_int, hn_eq]
  norm_num

/-! ### Part 4: From unimodular integral lattice to sum of three squares -/

private lemma gram_det_eq_sq_det
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (Matrix.of fun i j : Fin 3 => ⟪v i, v j⟫_ℝ).det =
      (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).det v) ^ 2 := by
  let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => b₀.repr (v j) i
  have hgram : (Matrix.of fun i j : Fin 3 => ⟪v i, v j⟫_ℝ) = M.transpose * M := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, M]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_three]
    have hcoord : ∀ (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
        b₀.repr x k = x.ofLp k := fun k x => by
      simp [b₀, EuclideanSpace.basisFun_repr]
    simp only [hcoord]
    ring
  have hdetM : b₀.det v = M.det := by
    rw [Module.Basis.det_apply]
    rfl
  rw [hgram, Matrix.det_mul, Matrix.det_transpose, hdetM, sq]

private lemma unimodular_integral_represents_norm_sq
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hdet : |((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).det v| = 1)
    (hint : ∀ i j : Fin 3, ∃ z : ℤ, ⟪v i, v j⟫_ℝ = (z : ℝ))
    (m : ℕ) (hm : ⟪v 2, v 2⟫_ℝ = (m : ℝ)) :
    ∃ a b c : ℕ, m = a ^ 2 + b ^ 2 + c ^ 2 := by
  -- Step 1: Minkowski gives unit lattice vector e₁ = ∑ c_i v_i
  obtain ⟨c, hc1⟩ := exists_unit_of_unimodular_integral_3d v hdet hint
  let e₁ : EuclideanSpace ℝ (Fin 3) := ∑ i, (c i : ℝ) • v i
  have he1_norm : ⟪e₁, e₁⟫_ℝ = 1 := hc1
  choose g hg using hint
  have h_inner_e1_int : ∀ i : Fin 3, ∃ d : ℤ, ⟪v i, e₁⟫_ℝ = (d : ℝ) := by
    intro i
    refine ⟨∑ j : Fin 3, c j * g i j, ?_⟩
    simp only [e₁, inner_sum, real_inner_smul_right, hg, Int.cast_sum, Int.cast_mul]
  choose d hd using h_inner_e1_int
  have hcd : c 0 * d 0 + c 1 * d 1 + c 2 * d 2 = 1 := by
    have hreal : ((c 0 * d 0 + c 1 * d 1 + c 2 * d 2 : ℤ) : ℝ) = 1 := by
      rw [← he1_norm]
      calc ((c 0 * d 0 + c 1 * d 1 + c 2 * d 2 : ℤ) : ℝ)
          = ∑ i : Fin 3, (c i : ℝ) * ⟪v i, e₁⟫_ℝ := by
              simp only [Fin.sum_univ_three, hd, Int.cast_add, Int.cast_mul]
        _ = ⟪∑ i : Fin 3, (c i : ℝ) • v i, e₁⟫_ℝ := by
              rw [sum_inner]
              refine Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]
        _ = ⟪e₁, e₁⟫_ℝ := rfl
    exact_mod_cast hreal
  -- Step 2: Extend c to U ∈ SL₃(ℤ) and form transformed basis w
  obtain ⟨U, hUdet, hU0, hU1, hU2⟩ := bezout_extend_sl3 c ⟨d, hcd⟩
  let w : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k => ∑ j : Fin 3, (U j k : ℝ) • v j
  have hw0 : w 0 = e₁ := by
    simp only [w, e₁, Fin.sum_univ_three, hU0, hU1, hU2]
  have hw_int : ∀ j k : Fin 3, ∃ z : ℤ, ⟪w j, w k⟫_ℝ = (z : ℝ) := by
    intro j k
    refine ⟨∑ a : Fin 3, ∑ b : Fin 3, U a j * U b k * g a b, ?_⟩
    have hlhs : ⟪w j, w k⟫_ℝ = ∑ a : Fin 3, ∑ b : Fin 3, (U a j : ℝ) * (U b k : ℝ) * (g a b : ℝ) := by
      simp only [w, sum_inner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [real_inner_smul_right, hg a b]
      ring
    rw [hlhs]
    push_cast
    rfl
  -- Gram determinant of w is 1
  have hgram_w : (Matrix.of fun j k : Fin 3 => ⟪w j, w k⟫_ℝ).det = 1 := by
    let Ur : Matrix (Fin 3) (Fin 3) ℝ := U.map (Int.cast : ℤ → ℝ)
    let Gv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ⟪v i, v j⟫_ℝ
    have hGw : (Matrix.of fun j k : Fin 3 => ⟪w j, w k⟫_ℝ) = Ur.transpose * Gv * Ur := by
      ext j k
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Ur, Gv,
        Matrix.map_apply]
      have hlhs : ⟪w j, w k⟫_ℝ = ∑ a : Fin 3, ∑ b : Fin 3, (U a j : ℝ) * (U b k : ℝ) * ⟪v a, v b⟫_ℝ := by
        simp only [w, sum_inner]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [real_inner_smul_right]
        ring
      rw [hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hdetGv : Gv.det = 1 := by
      rw [gram_det_eq_sq_det]
      have : |((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).det v| ^ 2 = 1 := by rw [hdet]; norm_num
      rwa [sq_abs] at this
    have hdetUr : Ur.det = 1 := by
      change ((Int.castRingHom ℝ).mapMatrix U).det = 1
      rw [← RingHom.map_det, hUdet, map_one]
    rw [hGw, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetUr, hdetGv]
    ring
  -- Step 3: Orthogonalize w 1, w 2 against e₁ = w 0
  obtain ⟨k1, hk1⟩ := hw_int 1 0
  obtain ⟨k2, hk2⟩ := hw_int 2 0
  let y₁ : EuclideanSpace ℝ (Fin 3) := w 1 - (k1 : ℝ) • e₁
  let y₂ : EuclideanSpace ℝ (Fin 3) := w 2 - (k2 : ℝ) • e₁
  have hw0_norm : ⟪w 0, w 0⟫_ℝ = 1 := by rw [hw0]; exact he1_norm
  have hy1_orth : ⟪y₁, e₁⟫_ℝ = 0 := by
    simp only [y₁, inner_sub_left, real_inner_smul_left, ← hw0, hw0_norm, mul_one, hk1, sub_self]
  have hy2_orth : ⟪y₂, e₁⟫_ℝ = 0 := by
    simp only [y₂, inner_sub_left, real_inner_smul_left, ← hw0, hw0_norm, mul_one, hk2, sub_self]
  have hy_int_A : ∃ A : ℤ, ⟪y₁, y₁⟫_ℝ = (A : ℝ) := by
    obtain ⟨w11, hw11⟩ := hw_int 1 1
    refine ⟨w11 - k1 * k1, ?_⟩
    have hk1' : ⟪w 0, w 1⟫_ℝ = (k1 : ℝ) := by rw [real_inner_comm, hk1]
    simp only [y₁, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      ← hw0, hw0_norm, hw11, hk1, hk1']
    push_cast; ring
  have hy_int_B : ∃ B : ℤ, ⟪y₁, y₂⟫_ℝ = (B : ℝ) := by
    obtain ⟨w12, hw12⟩ := hw_int 1 2
    refine ⟨w12 - k1 * k2, ?_⟩
    have hk2' : ⟪w 0, w 2⟫_ℝ = (k2 : ℝ) := by rw [real_inner_comm, hk2]
    simp only [y₁, y₂, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      ← hw0, hw0_norm, hw12, hk1, hk2']
    push_cast; ring
  have hy_int_C : ∃ C : ℤ, ⟪y₂, y₂⟫_ℝ = (C : ℝ) := by
    obtain ⟨w22, hw22⟩ := hw_int 2 2
    refine ⟨w22 - k2 * k2, ?_⟩
    have hk2' : ⟪w 0, w 2⟫_ℝ = (k2 : ℝ) := by rw [real_inner_comm, hk2]
    simp only [y₂, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      ← hw0, hw0_norm, hw22, hk2, hk2']
    push_cast; ring
  obtain ⟨A, hA⟩ := hy_int_A
  obtain ⟨B, hB⟩ := hy_int_B
  obtain ⟨C, hC⟩ := hy_int_C
  -- Check A * C - B^2 = 1 from Gram determinant of w
  have hdet2 : A * C - B ^ 2 = 1 := by
    have hreal : ((A * C - B ^ 2 : ℤ) : ℝ) = 1 := by
      have h1 : (Matrix.of fun j k : Fin 3 => ⟪w j, w k⟫_ℝ).det = 1 := hgram_w
      simp only [Matrix.det_fin_three, Matrix.of_apply] at h1
      have h00 : ⟪w 0, w 0⟫_ℝ = 1 := hw0_norm
      have h01 : ⟪w 0, w 1⟫_ℝ = (k1 : ℝ) := by rw [real_inner_comm, hk1]
      have h02 : ⟪w 0, w 2⟫_ℝ = (k2 : ℝ) := by rw [real_inner_comm, hk2]
      have h10 : ⟪w 1, w 0⟫_ℝ = (k1 : ℝ) := hk1
      have h20 : ⟪w 2, w 0⟫_ℝ = (k2 : ℝ) := hk2
      have h11 : ⟪w 1, w 1⟫_ℝ = (A : ℝ) + (k1 : ℝ) ^ 2 := by
        have := hA
        simp only [y₁, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          ← hw0, hw0_norm, hk1, h01] at this
        linarith
      have h12 : ⟪w 1, w 2⟫_ℝ = (B : ℝ) + (k1 : ℝ) * (k2 : ℝ) := by
        have := hB
        simp only [y₁, y₂, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          ← hw0, hw0_norm, hk1, h02] at this
        linarith
      have h21 : ⟪w 2, w 1⟫_ℝ = (B : ℝ) + (k1 : ℝ) * (k2 : ℝ) := by
        rw [real_inner_comm, h12]
      have h22 : ⟪w 2, w 2⟫_ℝ = (C : ℝ) + (k2 : ℝ) ^ 2 := by
        have := hC
        simp only [y₂, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          ← hw0, hw0_norm, hk2, h02] at this
        linarith
      rw [h00, h01, h02, h10, h20, h11, h12, h21, h22] at h1
      push_cast
      linarith
    exact_mod_cast hreal
  have hA_nonneg : (0 : ℤ) ≤ A := by
    have : (0 : ℝ) ≤ (A : ℝ) := hA ▸ real_inner_self_nonneg
    exact_mod_cast this
  have hA_pos : 0 < A := by
    by_contra hle
    have hA0 : A = 0 := by omega
    rw [hA0, zero_mul] at hdet2
    nlinarith
  -- Step 4: 2D Gauss reduction gives orthonormal e₂, e₃
  obtain ⟨p, q, r, s, hpq1, hrs1, horth23⟩ := gauss_reduce_2d A B C hA_pos hdet2
  let e₂ : EuclideanSpace ℝ (Fin 3) := (p : ℝ) • y₁ + (q : ℝ) • y₂
  let e₃ : EuclideanSpace ℝ (Fin 3) := (r : ℝ) • y₁ + (s : ℝ) • y₂
  have hB' : ⟪y₂, y₁⟫_ℝ = (B : ℝ) := by rw [real_inner_comm, hB]
  have he2_norm : ⟪e₂, e₂⟫_ℝ = 1 := by
    simp only [e₂, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hA, hB, hB', hC]
    have h1 : ((A * p ^ 2 + 2 * B * p * q + C * q ^ 2 : ℤ) : ℝ) = 1 := by exact_mod_cast hpq1
    push_cast at h1; linarith
  have he3_norm : ⟪e₃, e₃⟫_ℝ = 1 := by
    simp only [e₃, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hA, hB, hB', hC]
    have h1 : ((A * r ^ 2 + 2 * B * r * s + C * s ^ 2 : ℤ) : ℝ) = 1 := by exact_mod_cast hrs1
    push_cast at h1; linarith
  have he2_e3 : ⟪e₂, e₃⟫_ℝ = 0 := by
    simp only [e₂, e₃, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hA, hB, hB', hC]
    have h1 : ((A * p * r + B * (p * s + q * r) + C * q * s : ℤ) : ℝ) = 0 := by
      exact_mod_cast horth23
    push_cast at h1; linarith
  have hy1_orth' : ⟪e₁, y₁⟫_ℝ = 0 := by rw [real_inner_comm, hy1_orth]
  have hy2_orth' : ⟪e₁, y₂⟫_ℝ = 0 := by rw [real_inner_comm, hy2_orth]
  have he1_e2 : ⟪e₁, e₂⟫_ℝ = 0 := by
    simp only [e₂, inner_add_right, real_inner_smul_right, hy1_orth', hy2_orth', mul_zero, add_zero]
  have he1_e3 : ⟪e₁, e₃⟫_ℝ = 0 := by
    simp only [e₃, inner_add_right, real_inner_smul_right, hy1_orth', hy2_orth', mul_zero, add_zero]
  -- Step 5: {e₁, e₂, e₃} is an orthonormal basis of ℝ^3, and ⟪v 2, e_i⟫ ∈ ℤ
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![e₁, e₂, e₃]
  have he2_e1 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he1_e2]
  have he3_e1 : ⟪e₃, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he1_e3]
  have he3_e2 : ⟪e₃, e₂⟫_ℝ = 0 := by rw [real_inner_comm, he2_e3]
  have he_ortho : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact he1_norm
      | exact he2_norm
      | exact he3_norm
      | exact he1_e2
      | exact he1_e3
      | exact he2_e3
      | exact he2_e1
      | exact he3_e1
      | exact he3_e2
      | (simp [e, he1_norm, he2_norm, he3_norm, he1_e2, he1_e3, he2_e3, he2_e1, he3_e1, he3_e2])
  have hspan_e : Submodule.span ℝ (Set.range e) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card he_ortho.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])
  have hv2_mem : v 2 ∈ Submodule.span ℝ (Set.range e) := hspan_e ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hv2_mem
  obtain ⟨α, hα⟩ := hv2_mem
  have hα_eq : ∀ i : Fin 3, α i = ⟪v 2, e i⟫_ℝ := by
    intro i
    rw [← hα, sum_inner]
    rw [Finset.sum_eq_single i]
    · rw [real_inner_smul_left, orthonormal_iff_ite.mp he_ortho i i]
      simp
    · intro j _ hji
      rw [real_inner_smul_left, orthonormal_iff_ite.mp he_ortho j i, if_neg hji, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hparseval : ⟪v 2, v 2⟫_ℝ =
      ⟪v 2, e₁⟫_ℝ ^ 2 + ⟪v 2, e₂⟫_ℝ ^ 2 + ⟪v 2, e₃⟫_ℝ ^ 2 := by
    calc ⟪v 2, v 2⟫_ℝ
        = ⟪∑ i : Fin 3, α i • e i, v 2⟫_ℝ := by rw [hα]
      _ = ∑ i : Fin 3, α i * ⟪e i, v 2⟫_ℝ := by
            rw [sum_inner]
            exact Finset.sum_congr rfl fun i _ => real_inner_smul_left _ _ _
      _ = ∑ i : Fin 3, ⟪v 2, e i⟫_ℝ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hα_eq i, real_inner_comm (e i) (v 2), sq]
      _ = ⟪v 2, e₁⟫_ℝ ^ 2 + ⟪v 2, e₂⟫_ℝ ^ 2 + ⟪v 2, e₃⟫_ℝ ^ 2 := by
            simp [Fin.sum_univ_three, e]
  -- Show ⟪v 2, e₁⟫, ⟪v 2, e₂⟫, ⟪v 2, e₃⟫ are integers
  have hv2_w_int : ∀ k : Fin 3, ∃ z : ℤ, ⟪v 2, w k⟫_ℝ = (z : ℝ) := by
    intro k
    refine ⟨∑ j : Fin 3, U j k * g 2 j, ?_⟩
    simp only [w, inner_sum, real_inner_smul_right, hg, Int.cast_sum, Int.cast_mul]
  obtain ⟨z0, hz0⟩ := hv2_w_int 0
  obtain ⟨z1, hz1⟩ := hv2_w_int 1
  obtain ⟨z2, hz2⟩ := hv2_w_int 2
  have hz_e1 : ⟪v 2, e₁⟫_ℝ = (z0 : ℝ) := by rw [← hw0, hz0]
  have hz_e2 : ⟪v 2, e₂⟫_ℝ = ((p * (z1 - k1 * z0) + q * (z2 - k2 * z0) : ℤ) : ℝ) := by
    simp only [e₂, y₁, y₂, inner_add_right, inner_sub_right, real_inner_smul_right,
      hz_e1, hz1, hz2]
    push_cast; ring
  have hz_e3 : ⟪v 2, e₃⟫_ℝ = ((r * (z1 - k1 * z0) + s * (z2 - k2 * z0) : ℤ) : ℝ) := by
    simp only [e₃, y₁, y₂, inner_add_right, inner_sub_right, real_inner_smul_right,
      hz_e1, hz1, hz2]
    push_cast; ring
  set a₁ : ℤ := z0
  set a₂ : ℤ := p * (z1 - k1 * z0) + q * (z2 - k2 * z0)
  set a₃ : ℤ := r * (z1 - k1 * z0) + s * (z2 - k2 * z0)
  have hm_int : (m : ℤ) = a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 := by
    have hreal : ((m : ℤ) : ℝ) = ((a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 : ℤ) : ℝ) := by
      push_cast
      rw [← hm, hparseval, hz_e1, hz_e2, hz_e3]
    exact_mod_cast hreal
  refine ⟨a₁.natAbs, a₂.natAbs, a₃.natAbs, ?_⟩
  have hnat : ((m : ℕ) : ℤ) =
      ((a₁.natAbs ^ 2 + a₂.natAbs ^ 2 + a₃.natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast
    simp only [sq_abs]
    exact hm_int
  exact_mod_cast hnat

/-! ### Part 5: Explicit Ankeny basis for `m ≥ 3` with `¬ 4 ∣ m` and `m % 8 ≠ 7` -/

private lemma three_squares_of_ge_three (m : ℕ) (hm3 : 3 ≤ m) (h4 : ¬ 4 ∣ m) (h8 : m % 8 ≠ 7) :
    ∃ a b c : ℕ, m = a ^ 2 + b ^ 2 + c ^ 2 := by
  obtain ⟨d, t, s, b, hd_pos, hcop, hdb, hmt, hmts⟩ := exists_dtsb m hm3 h4 h8
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_posR
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsdm_pos : 0 < Real.sqrt ((d : ℝ) * (m : ℝ)) := Real.sqrt_pos.mpr (mul_pos hd_posR hm_pos)
  let Φ : ℤ × ℤ × ℤ → EuclideanSpace ℝ (Fin 3) := fun ⟨x, y, z⟩ =>
    WithLp.toLp 2 ![(((d : ℝ) * (x : ℝ) + (b : ℝ) * (y : ℝ)) / Real.sqrt ((d : ℝ) * (m : ℝ))),
                    ((y : ℝ) / Real.sqrt (d : ℝ)),
                    ((z : ℝ) / Real.sqrt (m : ℝ))]
  let u : Fin 3 → ℤ × ℤ × ℤ := ![(1, 0, s * (d : ℤ)), (0, 1, s * b), (0, 0, (m : ℤ))]
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j => Φ (u j)
  have hdet : |((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).det v| = 1 := by
    let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have hdet_eq : b₀.det v = 1 := by
      rw [Module.Basis.det_apply]
      have hcoord : ∀ i j : Fin 3, b₀.toMatrix v i j = (v j).ofLp i := fun i j => by
        simp [b₀, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
      rw [Matrix.det_fin_three]
      simp only [hcoord]
      simp only [v, u, Φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Int.cast_one, Int.cast_zero, mul_one, mul_zero,
        add_zero, zero_add, zero_div]
      have hsq : Real.sqrt ((d : ℝ) * (m : ℝ)) * Real.sqrt (d : ℝ) * Real.sqrt (m : ℝ) =
          (d : ℝ) * (m : ℝ) := by
        rw [Real.sqrt_mul hd_posR.le]
        calc Real.sqrt (d : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (d : ℝ) * Real.sqrt (m : ℝ)
            = (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) *
                (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
          _ = (d : ℝ) * (m : ℝ) := by
                rw [Real.mul_self_sqrt hd_posR.le, Real.mul_self_sqrt hm_pos.le]
      field_simp [hsdm_pos.ne', hsd_pos.ne', hsm_pos.ne']
      push_cast
      nlinarith [hsq]
    rw [hdet_eq, abs_one]
  -- Integral inner products for all pairs u_i, u_j
  have hu_cong : ∀ i : Fin 3,
      (m : ℤ) ∣ t * (u i).2.2 - ((d : ℤ) * (u i).1 + b * (u i).2.1) := by
    intro i
    fin_cases i
    · change (m : ℤ) ∣ t * (s * (d : ℤ)) - ((d : ℤ) * 1 + b * 0)
      have : t * (s * (d : ℤ)) - ((d : ℤ) * 1 + b * 0) = (t * s - 1) * (d : ℤ) := by ring
      rw [this]; exact dvd_mul_of_dvd_left hmts _
    · change (m : ℤ) ∣ t * (s * b) - ((d : ℤ) * 0 + b * 1)
      have : t * (s * b) - ((d : ℤ) * 0 + b * 1) = (t * s - 1) * b := by ring
      rw [this]; exact dvd_mul_of_dvd_left hmts _
    · change (m : ℤ) ∣ t * (m : ℤ) - ((d : ℤ) * 0 + b * 0)
      have : t * (m : ℤ) - ((d : ℤ) * 0 + b * 0) = (m : ℤ) * t := by ring
      rw [this]; exact dvd_mul_right _ _
  have hint : ∀ i j : Fin 3, ∃ z : ℤ, ⟪v i, v j⟫_ℝ = (z : ℝ) := by
    intro i j
    set x₁ := (u i).1; set y₁ := (u i).2.1; set z₁ := (u i).2.2
    set x₂ := (u j).1; set y₂ := (u j).2.1; set z₂ := (u j).2.2
    set N : ℤ := ((d : ℤ) * x₁ + b * y₁) * ((d : ℤ) * x₂ + b * y₂) +
        (m : ℤ) * y₁ * y₂ + (d : ℤ) * z₁ * z₂
    -- d ∣ N
    have hd_N : (d : ℤ) ∣ N := by
      have hrewrite : N = (d : ℤ) * ((d : ℤ) * x₁ * x₂ + b * (x₁ * y₂ + x₂ * y₁) + z₁ * z₂) +
          (b ^ 2 + (m : ℤ)) * (y₁ * y₂) := by
        dsimp only [N]; ring
      rw [hrewrite]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hdb _)
    -- m ∣ N (multiply by t^2, using gcd(t, m) = 1 from m ∣ t * s - 1)
    have hm_N : (m : ℤ) ∣ N := by
      obtain ⟨k₁, hk₁⟩ := hu_cong i
      obtain ⟨k₂, hk₂⟩ := hu_cong j
      have ht1 : t * z₁ = (d : ℤ) * x₁ + b * y₁ + (m : ℤ) * k₁ := by linarith
      have ht2 : t * z₂ = (d : ℤ) * x₂ + b * y₂ + (m : ℤ) * k₂ := by linarith
      have ht2N : (m : ℤ) ∣ t ^ 2 * N := by
        have hcalc : t ^ 2 * N =
            (t ^ 2 + (d : ℤ)) * ((d : ℤ) * x₁ + b * y₁) * ((d : ℤ) * x₂ + b * y₂) +
            (m : ℤ) * (t ^ 2 * y₁ * y₂ + (d : ℤ) * k₁ * ((d : ℤ) * x₂ + b * y₂) +
              (d : ℤ) * k₂ * ((d : ℤ) * x₁ + b * y₁) + (d : ℤ) * (m : ℤ) * k₁ * k₂) := by
          dsimp only [N]
          calc t ^ 2 * (((d : ℤ) * x₁ + b * y₁) * ((d : ℤ) * x₂ + b * y₂) +
                  (m : ℤ) * y₁ * y₂ + (d : ℤ) * z₁ * z₂)
              = t ^ 2 * ((d : ℤ) * x₁ + b * y₁) * ((d : ℤ) * x₂ + b * y₂) +
                  (m : ℤ) * (t ^ 2 * y₁ * y₂) + (d : ℤ) * (t * z₁) * (t * z₂) := by ring
            _ = _ := by rw [ht1, ht2]; ring
        rw [hcalc]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hmt _) _) (dvd_mul_right _ _)
      have hts_cop : IsCoprime t (m : ℤ) := by
        obtain ⟨k, hk⟩ := hmts
        exact ⟨s, -k, by linarith⟩
      exact (hts_cop.pow_left (m := 2)).symm.dvd_of_dvd_mul_left ht2N
    have hdm_N : (d : ℤ) * (m : ℤ) ∣ N := hcop.isCoprime.mul_dvd hd_N hm_N
    obtain ⟨qN, hqN⟩ := hdm_N
    refine ⟨qN, ?_⟩
    have hinner : ⟪v i, v j⟫_ℝ = (N : ℝ) / ((d : ℝ) * (m : ℝ)) := by
      simp only [v, Φ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hNcast : (N : ℝ) = ((d : ℝ) * (x₁ : ℝ) + (b : ℝ) * (y₁ : ℝ)) *
            ((d : ℝ) * (x₂ : ℝ) + (b : ℝ) * (y₂ : ℝ)) +
            (m : ℝ) * (y₁ : ℝ) * (y₂ : ℝ) + (d : ℝ) * (z₁ : ℝ) * (z₂ : ℝ) := by
        dsimp only [N]; push_cast; ring
      rw [hNcast]
      field_simp [hsdm_pos.ne', hsd_pos.ne', hsm_pos.ne', hd_posR.ne', hm_pos.ne']
      rw [Real.sq_sqrt (mul_pos hd_posR hm_pos).le, Real.sq_sqrt hd_posR.le,
        Real.sq_sqrt hm_pos.le]
      dsimp only [x₁, y₁, z₁, x₂, y₂, z₂]
      ring
    rw [hinner]
    have hqN_R : (N : ℝ) = (d : ℝ) * (m : ℝ) * (qN : ℝ) := by exact_mod_cast hqN
    rw [hqN_R, mul_div_cancel_left₀ _ (mul_pos hd_posR hm_pos).ne']
  have hv2_norm : ⟪v 2, v 2⟫_ℝ = (m : ℝ) := by
    simp only [v, u, Φ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Int.cast_zero, mul_zero, add_zero, zero_div, zero_add]
    rw [div_mul_div_comm, Real.mul_self_sqrt hm_pos.le]
    push_cast
    exact mul_div_cancel_left₀ _ hm_pos.ne'
  exact unimodular_integral_represents_norm_sq v hdet hint m hv2_norm

theorem h1_proof : OMA.R_oeis_a301375_R1.H1 := by
  intro n h4 h8
  match n with
  | 0 => exact ⟨0, 0, 0, by norm_num⟩
  | 1 => exact ⟨1, 0, 0, by norm_num⟩
  | 2 => exact ⟨1, 1, 0, by norm_num⟩
  | n + 3 => exact three_squares_of_ge_three (n + 3) (by omega) h4 h8

end OMA.P_oeis_a301375_R1_H1

theorem OMA.solution : OMA.R_oeis_a301375_R1.H1 :=
  OMA.P_oeis_a301375_R1_H1.h1_proof
