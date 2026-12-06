import OMAStatements.S_oeis_a302975
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

open OMA.S_oeis_a302975

theorem OMA.solution : type_of% @OMA.S_oeis_a302975.main := fun n hn => by
  have ht : 0 < tau n := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
  have hden : a n = (n ^ tau n) / (n ^ tau n).gcd (tau n ^ n) := by
    unfold a; rw [← Nat.cast_pow, ← Nat.cast_pow, Rat.natCast_div_eq_divInt, Rat.divInt_ofNat, Rat.den_mkRat]; simp [hn.ne']
  have heb (e : ℕ) : e * (e + 1) ≤ 3 ^ e := by
    induction e with
    | zero => decide
    | succ e ih => cases e with
      | zero => decide
      | succ e => rw [pow_succ]; nlinarith [sq_nonneg (e : ℤ), Nat.zero_le e]
  have hde (p : ℕ) : Even ((a n).factorization p) := by
    rw [hden, Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd (pow_ne_zero _ hn.ne') (pow_ne_zero _ ht.ne')]
    simp only [Nat.factorization_pow, Finsupp.tsub_apply, Finsupp.inf_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [show tau n * n.factorization p - min (tau n * n.factorization p) (n * (tau n).factorization p) =
      tau n * n.factorization p - n * (tau n).factorization p by omega]
    have hbe : Even (tau n * n.factorization p) := by
      by_cases hmem : p ∈ n.primeFactors
      · have hd : n.factorization p + 1 ∣ tau n := by rw [tau, Nat.card_divisors hn.ne']; exact Finset.dvd_prod_of_mem _ hmem
        by_cases he : Even (n.factorization p)
        · exact he.mul_left _
        · obtain ⟨k, hk⟩ := hd
          rw [hk]; exact ((by simp [Nat.even_add_one, he] : Even (n.factorization p + 1)).mul_right _).mul_right _
      · have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hmem
        simp [hz]
    by_cases hpar : Even n
    · exact hbe.tsub (hpar.mul_right _)
    · by_cases hz : (tau n).factorization p = 0
      · simpa [hz] using hbe
      · have hob : tau n * n.factorization p ≤ n := by
          by_cases hmem : p ∈ n.primeFactors
          · have h3 : 3 ≤ p := by
              have := (Nat.prime_of_mem_primeFactors hmem).two_le
              have h2 : p ≠ 2 := by rintro rfl; exact hpar (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hmem))
              omega
            have hc : tau n = (n.factorization p + 1) * ∏ q ∈ n.primeFactors.erase p, (n.factorization q + 1) := by
              rw [tau, Nat.card_divisors hn.ne']; exact (Finset.mul_prod_erase n.primeFactors _ hmem).symm
            have hsmall : (∏ q ∈ n.primeFactors.erase p, (n.factorization q + 1)) ≤
                ∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q := Finset.prod_le_prod' fun q hq =>
              Nat.le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2).two_le _)
            calc tau n * n.factorization p = (n.factorization p * (n.factorization p + 1)) * ∏ q ∈ n.primeFactors.erase p, (n.factorization q + 1) := by rw [hc]; ring
              _ ≤ p ^ n.factorization p * ∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q :=
                Nat.mul_le_mul ((heb _).trans (Nat.pow_le_pow_left h3 _)) hsmall
              _ = n := by rw [Finset.mul_prod_erase n.primeFactors (fun q => q ^ n.factorization q) hmem]; exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
          · have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hmem
            simp [hz]
        have hle : n ≤ n * (tau n).factorization p := by simpa using Nat.mul_le_mul_left n (show 1 ≤ (tau n).factorization p by omega)
        rw [Nat.sub_eq_zero_of_le (hob.trans hle)]; simp
  rw [Nat.prod_primeFactors_pow_factorization (n := a n) (Rat.den_ne_zero _)]
  exact (Finset.isSquare_prod _ fun p _ => (hde p).isSquare_pow p).exists_sq
