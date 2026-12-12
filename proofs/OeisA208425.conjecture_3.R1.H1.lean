import OMAReductions.R_OeisA208425_conjecture_3_R1
import Mathlib

-- Proof of OeisA208425.conjecture_3.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `OeisA208425.conjecture_3.R1.H1`

1. Discharges $p = 2$ by direct calculation (`a 0 + a 1 = 2`, `4 / 2 = 2`).
2. For any prime $p \ge 5$ with $p \equiv 2 \pmod 3$, shows $p \equiv 5 \pmod 6$ and
   $2(p + 1)/3 < p$, so $p \nmid (2(p+1)/3)!$, hence $\gcd(\binom{2(p+1)/3}{(p+1)/3}, p^2) = 1$.
3. Bridges `q.num % (p ^ 2 : ℤ) = 0` for `q = S - 2p / C` (`gcd(C, p^2) = 1`) to the pure `ℕ`
   congruence `C * S ≡ 2 * p [MOD p ^ 2]`.
-/

namespace OMA.P_OeisA208425_conjecture_3_R1_H1

open OeisA208425

private lemma coprime_binom_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hmod : p % 3 = 2) :
    Nat.Coprime ((2 * (p + 1) / 3).choose ((p + 1) / 3)) p := by
  have hlt : 2 * (p + 1) / 3 < p := by omega
  have hnot_fac : ¬ p ∣ (2 * (p + 1) / 3).factorial := by
    rw [hp.dvd_factorial]
    omega
  have hdvd_fac : (2 * (p + 1) / 3).choose ((p + 1) / 3) ∣ (2 * (p + 1) / 3).factorial := by
    have hmul := Nat.choose_mul_factorial_mul_factorial (show (p + 1) / 3 ≤ 2 * (p + 1) / 3 by omega)
    exact ⟨((p + 1) / 3).factorial * (2 * (p + 1) / 3 - (p + 1) / 3).factorial,
      by rw [← mul_assoc]; exact hmul.symm⟩
  have hnot : ¬ p ∣ (2 * (p + 1) / 3).choose ((p + 1) / 3) := fun h => hnot_fac (dvd_trans h hdvd_fac)
  exact (hp.coprime_iff_not_dvd.mpr hnot).symm

private lemma rat_num_mod_iff {p C S : ℕ} (hcop : Nat.Coprime C p) (hCpos : 0 < C) :
    ((S : ℚ) - (2 * p : ℚ) / (C : ℚ)).num % (p ^ 2 : ℤ) = 0 ↔
    C * S ≡ 2 * p [MOD p ^ 2] := by
  set q : ℚ := (S : ℚ) - (2 * p : ℚ) / (C : ℚ)
  have hCq : (C : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hCpos)
  have hq_eq : q = ((((C * S : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ) : ℤ) : ℚ) / (C : ℚ) := by
    dsimp [q]
    push_cast
    field_simp [hCq]
  have hcross : q.num * (C : ℤ) = (((C * S : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ)) * (q.den : ℤ) := by
    have h1 : (q.num : ℚ) * (C : ℚ) = ((((C * S : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ) : ℤ) : ℚ) * (q.den : ℚ) := by
      have hqd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
      have hnum : (q.num : ℚ) = q * (q.den : ℚ) := by
        rw [Rat.mul_den_eq_num]
      rw [hnum, hq_eq]
      field_simp [hCq]
    exact_mod_cast h1
  have hcopC : IsCoprime ((C : ℤ)) ((p : ℤ) ^ 2) := by
    have : Nat.Coprime C (p ^ 2) := hcop.pow_right 2
    exact_mod_cast this.isCoprime
  have hcopDen : IsCoprime (q.den : ℤ) ((p : ℤ) ^ 2) := by
    have hden_dvd_nat : q.den ∣ C := by
      have habs : (q.den : ℤ) ∣ q.num * (C : ℤ) := ⟨((C * S : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ), by linarith⟩
      have habs_nat : q.den ∣ q.num.natAbs * C := by
        have := Int.natCast_dvd.mp habs
        simpa [Int.natAbs_mul] using this
      exact q.reduced.symm.dvd_of_dvd_mul_left habs_nat
    obtain ⟨t, ht⟩ := hden_dvd_nat
    have htZ : (C : ℤ) = (q.den : ℤ) * (t : ℤ) := by exact_mod_cast ht
    rw [htZ] at hcopC
    exact hcopC.of_mul_left_left
  constructor
  · intro h0
    have hdvd_num : ((p : ℤ) ^ 2) ∣ q.num := Int.dvd_of_emod_eq_zero h0
    have hdvd_rhs : ((p : ℤ) ^ 2) ∣ (((C * S : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ)) * (q.den : ℤ) := by
      rw [← hcross]
      exact dvd_mul_of_dvd_left hdvd_num (C : ℤ)
    have hdvd_diff : ((p : ℤ) ^ 2) ∣ ((C * S : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ) :=
      hcopDen.symm.dvd_of_dvd_mul_right hdvd_rhs
    have hzmod : ((C * S : ℕ) : ℤ) ≡ ((2 * p : ℕ) : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      simpa using hdvd_diff.neg_right
    exact Int.natCast_modEq_iff.mp hzmod
  · intro hmod
    have hzmod : ((C * S : ℕ) : ℤ) ≡ ((2 * p : ℕ) : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] :=
      Int.natCast_modEq_iff.mpr hmod
    have hdvd_diff : ((p : ℤ) ^ 2) ∣ ((C * S : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ) := by
      have := (Int.modEq_iff_dvd.mp hzmod.symm)
      simpa using this
    have hdvd_lhs : ((p : ℤ) ^ 2) ∣ q.num * (C : ℤ) := by
      rw [hcross]
      exact dvd_mul_of_dvd_left hdvd_diff (q.den : ℤ)
    have hdvd_num : ((p : ℤ) ^ 2) ∣ q.num := hcopC.symm.dvd_of_dvd_mul_right hdvd_lhs
    exact Int.emod_eq_zero_of_dvd hdvd_num

theorem proof : OMA.R_OeisA208425_conjecture_3_R1.H1 := by
  constructor
  · intro h p hp hp5 hp6
    have hcop := coprime_binom_prime hp hp5 (by omega)
    have hCpos : 0 < (2 * (p + 1) / 3).choose ((p + 1) / 3) :=
      Nat.choose_pos (by omega)
    have hsum_cast : (∑ k ∈ Finset.range p, (a k : ℚ)) = ((∑ k ∈ Finset.range p, a k : ℕ) : ℚ) := by
      push_cast; rfl
    have hres := h p hp (by omega)
    rw [hsum_cast] at hres
    exact (rat_num_mod_iff hcop hCpos).mp hres
  · intro h p hp hmod
    by_cases hp2 : p = 2
    · subst hp2
      have hsum : (∑ k ∈ Finset.range 2, (a k : ℚ)) = 2 := by
        simp [Finset.sum_range_succ, a_0, a_1]
        norm_num
      have hbin : ((2 * (2 + 1) / 3).choose ((2 + 1) / 3) : ℚ) = 2 := by decide
      rw [hsum, hbin]
      norm_num
    · have hp5 : 5 ≤ p := by
        have hodd := hp.eq_two_or_odd.resolve_left hp2
        omega
      have hp6 : p % 6 = 5 := by
        have hodd := hp.eq_two_or_odd.resolve_left hp2
        omega
      have hcop := coprime_binom_prime hp hp5 hmod
      have hCpos : 0 < (2 * (p + 1) / 3).choose ((p + 1) / 3) :=
        Nat.choose_pos (by omega)
      have hsum_cast : (∑ k ∈ Finset.range p, (a k : ℚ)) = ((∑ k ∈ Finset.range p, a k : ℕ) : ℚ) := by
        push_cast; rfl
      rw [hsum_cast]
      exact (rat_num_mod_iff hcop hCpos).mpr (h p hp hp5 hp6)

end OMA.P_OeisA208425_conjecture_3_R1_H1

theorem OMA.solution : OMA.R_OeisA208425_conjecture_3_R1.H1 :=
  OMA.P_OeisA208425_conjecture_3_R1_H1.proof
