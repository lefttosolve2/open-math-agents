import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R2.H2
-- Credit: @usjpin

/-!
# Order splits by divisibility by `p` (Erdős 1052, `...R1.H1.R2.H2`)

If `ord := orderOf (q : ZMod (p ^ 2))` is nonzero then `q` is a unit mod `p ^ 2`, so
`ord ∣ φ (p ^ 2) = p * (p - 1)`. Either
* `p ∣ ord`: then `p ∣ 2 * e`, hence (as `p` is odd) `p ∣ e = n.factorization q` (`H1`), or
* `p ∤ ord`: then `ord ∣ p - 1`, the Wieferich-type case `q ^ (p - 1) ≡ 1 [MOD p ^ 2]` (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R1

/-- Case `p ∣ ord`: then `p` divides the exponent of `q`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors,
      orderOf (q : ZMod (p ^ 2)) ≠ 0 →
      orderOf (q : ZMod (p ^ 2)) ∣ 2 * n.factorization q →
      ¬ orderOf (q : ZMod (p ^ 2)) ∣ n.factorization q →
      p ∣ orderOf (q : ZMod (p ^ 2)) → p ∣ n.factorization q → p ≤ A

/-- Case `p ∤ ord`: then the order divides `p - 1` (Wieferich-type base). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors,
      orderOf (q : ZMod (p ^ 2)) ≠ 0 →
      orderOf (q : ZMod (p ^ 2)) ∣ 2 * n.factorization q →
      ¬ orderOf (q : ZMod (p ^ 2)) ∣ n.factorization q →
      orderOf (q : ZMod (p ^ 2)) ∣ p - 1 → p ≤ A

theorem order_dvd_totient {p q : ℕ} (hp : p.Prime) (h0 : orderOf (q : ZMod (p ^ 2)) ≠ 0) :
    orderOf (q : ZMod (p ^ 2)) ∣ p * (p - 1) := by
  have hf : IsOfFinOrder (q : ZMod (p ^ 2)) := by
    by_contra h
    exact h0 (orderOf_eq_zero_iff.mpr h)
  obtain ⟨u, hu⟩ := hf.isUnit
  have ht : (q : ZMod (p ^ 2)) ^ Nat.totient (p ^ 2) = 1 := by
    rw [← hu, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one]
  have := orderOf_dvd_of_pow_eq_one ht
  rwa [Nat.totient_prime_pow hp (by norm_num), pow_one] at this

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, fun n hn hcard p hp hodd q hq h0 h2 hn1 => ?_⟩
  by_cases hpd : p ∣ orderOf (q : ZMod (p ^ 2))
  · have h2e : p ∣ 2 * n.factorization q := hpd.trans h2
    have he : p ∣ n.factorization q := by
      rcases (Nat.Prime.dvd_mul hp).mp h2e with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h) hodd
      · exact h
    exact (hA n hn hcard p hp hodd q hq h0 h2 hn1 hpd he).trans (le_max_left A B)
  · have hcop : Nat.Coprime (orderOf (q : ZMod (p ^ 2))) p :=
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd))
    have hd : orderOf (q : ZMod (p ^ 2)) ∣ p - 1 :=
      hcop.dvd_of_dvd_mul_left (order_dvd_totient hp h0)
    exact (hB n hn hcard p hp hodd q hq h0 h2 hn1 hd).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R1
