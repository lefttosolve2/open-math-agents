import OMAReductions.R_OeisA83753_conjecture_R1
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.ByContra

/-!
# Reduction R1 of the odd-length prime-exponent palindrome exclusion

The raw digit polynomial of a palindromic root is reciprocal. Its powers have
symmetric raw coefficients. If the normalized digits are also symmetric and
have the same length, the carry recurrence forces all carries to vanish. For
exponent at least five, two endpoint terms already produce a raw coefficient
at least ten. Thus a palindromic root of a palindromic power must gain digits
beyond the length predicted by the raw polynomial degree.
-/

-- Credit: @Ho2ru

namespace OMA.R_OeisA83753_conjecture_R1_H1_R1

open OeisA83753

namespace A083753Radix

/-- When both the raw coefficients and the output digits have the same reflection
symmetry, normalization with zero endpoint carries cannot have an internal carry. -/
theorem decimalCarries_zero (a d c : ℕ → ℕ) (n : ℕ)
    (hstart : c 0 = 0) (hend : c n = 0)
    (ha : ∀ i < n, a i = a (n - 1 - i))
    (hd : ∀ i < n, d i = d (n - 1 - i))
    (hstep : ∀ i < n, a i + c i = d i + 10 * c (i + 1)) :
    ∀ i ≤ n, c i = 0 := by
  have zeroPair : ∀ i ≤ n, c i = 0 ∧ c (n - i) = 0 := by
    intro i
    induction i with
    | zero =>
        intro _
        simpa only [Nat.sub_zero] using And.intro hstart hend
    | succ i ih =>
        intro hi
        have hi' : i < n := Nat.lt_of_succ_le hi
        obtain ⟨hleft, hright⟩ := ih hi'.le
        let j := n - 1 - i
        have hj : j < n := by dsimp [j]; omega
        have hjStep : j + 1 = n - i := by dsimp [j]; omega
        have hjReverse : j = n - (i + 1) := by dsimp [j]; omega
        have hfront := hstep i hi'
        have hback := hstep j hj
        have haj : a j = a i := (ha i hi').symm
        have hdj : d j = d i := (hd i hi').symm
        rw [hleft] at hfront
        rw [haj, hdj, hjStep, hright] at hback
        constructor
        · omega
        · rw [← hjReverse]
          omega
  exact fun i hi => (zeroPair i hi).1

/-- In the same situation normalization leaves every coefficient unchanged. -/
theorem decimalCoefficients_eq (a d c : ℕ → ℕ) (n : ℕ)
    (hstart : c 0 = 0) (hend : c n = 0)
    (ha : ∀ i < n, a i = a (n - 1 - i))
    (hd : ∀ i < n, d i = d (n - 1 - i))
    (hstep : ∀ i < n, a i + c i = d i + 10 * c (i + 1)) :
    ∀ i < n, a i = d i := by
  have hzero := decimalCarries_zero a d c n hstart hend ha hd hstep
  intro i hi
  simpa [hzero i hi.le, hzero (i + 1) (Nat.succ_le_of_lt hi)] using hstep i hi

end A083753Radix

namespace A083753Symmetric

open Polynomial
open scoped BigOperators

private theorem reflected_digit (l : List ℕ) (hpal : l.reverse = l) {i : ℕ}
    (hi : i < l.length) : l.getD i 0 = l.getD (l.length - 1 - i) 0 := by
  simpa only [hpal] using congrFun (List.getD_reverse i hi) 0

private def carry (l : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (l.getD i 0 + carry l i) / 10

private theorem division_eq_carry_add (l : List ℕ) (i : ℕ) (hi : i ≤ l.length) :
    Nat.ofDigits 10 l / 10^i = carry l i + Nat.ofDigits 10 (l.drop i) := by
  induction i with
  | zero => simp [carry]
  | succ i ih =>
    have hlt : i < l.length := by omega
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ih (by omega), List.drop_eq_getElem_cons hlt,
      Nat.ofDigits_cons, ← Nat.add_assoc, Nat.add_mul_div_left _ _ (by decide)]
    rw [carry, List.getD_eq_getElem _ _ hlt, Nat.add_comm (carry l i)]

private theorem carry_step (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l.getD i 0 + carry l i =
      (Nat.digits 10 (Nat.ofDigits 10 l)).getD i 0 + 10 * carry l (i+1) := by
  have hmod : (Nat.digits 10 (Nat.ofDigits 10 l)).getD i 0 =
      (l.getD i 0 + carry l i) % 10 := by
    rw [Nat.getD_digits _ _ (by decide), division_eq_carry_add l i hi.le,
      List.drop_eq_getElem_cons hi, Nat.ofDigits_cons, ← Nat.add_assoc,
      Nat.add_mul_mod_self_left, List.getD_eq_getElem _ _ hi, Nat.add_comm (carry l i)]
  rw [hmod, carry]
  exact (Nat.mod_add_div _ 10).symm

/-- A raw symmetric coefficient list with the same length as its palindromic
decimal normalization already consists of single decimal digits. -/
theorem raw_coefficients_lt_ten (l : List ℕ)
    (hraw : ∀ i < l.length, l.getD i 0 = l.getD (l.length-1-i) 0)
    (hlen : (Nat.digits 10 (Nat.ofDigits 10 l)).length = l.length)
    (hpal : (Nat.digits 10 (Nat.ofDigits 10 l)).reverse = Nat.digits 10 (Nat.ofDigits 10 l)) :
    ∀ i < l.length, l.getD i 0 < 10 := by
  let digits := Nat.digits 10 (Nat.ofDigits 10 l)
  have hfinal : carry l l.length = 0 := by
    have hlt : Nat.ofDigits 10 l < 10^l.length :=
      (Nat.digits_length_le_iff (by decide) _).mp hlen.le
    have h := division_eq_carry_add l l.length le_rfl
    simpa only [Nat.div_eq_of_lt hlt, List.drop_length, Nat.ofDigits_nil, Nat.add_zero, eq_comm] using h
  have hsym : ∀ i < l.length, digits.getD i 0 = digits.getD (l.length-1-i) 0 := by
    intro i hi
    have h : i < digits.length := hlen.symm ▸ hi
    simpa only [show digits.length = l.length from hlen] using reflected_digit digits hpal h
  have heq := A083753Radix.decimalCoefficients_eq (fun i => l.getD i 0)
    (fun i => digits.getD i 0) (carry l) l.length rfl hfinal hraw hsym (carry_step l)
  intro i hi
  rw [heq i hi, List.getD_eq_getElem _ _ (hlen.symm ▸ hi)]
  exact Nat.digits_lt_base (by decide) (List.getElem_mem _)

private noncomputable def digitPolynomial : List ℕ → ℕ[X]
  | [] => 0
  | a::l => C a + X * digitPolynomial l

private theorem eval_digitPolynomial (l : List ℕ) :
    (digitPolynomial l).eval 10 = Nat.ofDigits 10 l := by
  induction l with
  | nil => simp [digitPolynomial]
  | cons a l ih => simp [digitPolynomial, Nat.ofDigits_cons, ih]

private theorem coeff_digitPolynomial (l : List ℕ) (i : ℕ) :
    (digitPolynomial l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [digitPolynomial]
  | cons a l ih =>
    cases i with
    | zero => simp [digitPolynomial]
    | succ i => simp [digitPolynomial, Polynomial.coeff_X_mul, ih]

private theorem coeff_pow_mono {P Q : ℕ[X]} (h : ∀ i, P.coeff i ≤ Q.coeff i) (p : ℕ) :
    ∀ i, (P^p).coeff i ≤ (Q^p).coeff i := by
  induction p with
  | zero => intro i; simp
  | succ p ih =>
    intro i
    simp only [pow_succ, Polynomial.coeff_mul]
    exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul (ih j.1) (h j.2)

private theorem choose_two_le_coeff_pow {P : ℕ[X]} {d p : ℕ} (hd : 0 < d)
    (hp : 2 ≤ p) (h₀ : P.coeff 0 ≠ 0) (h₁ : P.coeff d ≠ 0) :
    p.choose 2 ≤ (P^p).coeff (2*d) := by
  let Q : ℕ[X] := X^d + 1
  have hcoeff (i : ℕ) : Q.coeff i ≤ P.coeff i := by
    by_cases hi0 : i = 0
    · subst i
      simpa [Q, Polynomial.coeff_X_pow, Ne.symm hd.ne'] using Nat.one_le_iff_ne_zero.mpr h₀
    by_cases hid : i = d
    · subst i
      simpa [Q, Polynomial.coeff_X_pow, Polynomial.coeff_one, hd.ne'] using Nat.one_le_iff_ne_zero.mpr h₁
    simp [Q, Polynomial.coeff_X_pow, Polynomial.coeff_one, hi0, hid]
  refine le_trans ?_ (coeff_pow_mono hcoeff p (2*d))
  change p.choose 2 ≤ ((X^d + 1 : ℕ[X])^p).coeff (2*d)
  rw [add_pow, Polynomial.finsetSum_coeff]
  have hr : 2 ∈ Finset.range (p+1) := Finset.mem_range.mpr (by omega)
  have hterm := Finset.single_le_sum
    (f := fun j => (((X^d : ℕ[X])^j * 1^(p-j) * (p.choose j : ℕ[X])).coeff (2*d)))
    (fun _ _ => Nat.zero_le _) hr
  simpa only [one_pow, mul_one, ← pow_mul, Polynomial.coeff_mul_natCast, Nat.mul_comm d 2,
    Polynomial.coeff_X_pow_self, one_mul, Nat.cast_id] using hterm

private theorem reverse_pow_eq {P : ℕ[X]} (h : P.reverse = P) (p : ℕ) :
    (P^p).reverse = P^p := by
  induction p with
  | zero => simpa only [pow_zero, ← Polynomial.C_1] using Polynomial.reverse_C (1 : ℕ)
  | succ p ih => rw [pow_succ, Polynomial.reverse_mul_of_domain, ih, h]

/-- For exponent at least five, a palindromic power of a palindromic root gains
at least one digit beyond the length of the raw reciprocal polynomial power. -/
theorem palindromic_pow_length_gain {x p : ℕ} (hx : 1 < x) (hp : 5 ≤ p)
    (hxPal : (Nat.digits 10 x).reverse = Nat.digits 10 x)
    (hpPal : (Nat.digits 10 (x^p)).reverse = Nat.digits 10 (x^p)) :
    p * ((Nat.digits 10 x).length - 1) + 1 < (Nat.digits 10 (x^p)).length := by
  let l := Nat.digits 10 x
  let d := l.length - 1
  let P := digitPolynomial l
  have hxpos : x ≠ 0 := by omega
  have hpos : 0 < l.length := List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr hxpos)
  have hlen : l.length = d+1 := by dsimp [d]; omega
  change p*d+1 < (Nat.digits 10 (x^p)).length
  by_contra! hupper
  have hxlower : 10^d ≤ x :=
    (Nat.lt_digits_length_iff (by decide) x).mp (by change d < l.length; omega)
  have hpow_lower : 10^(p*d) ≤ x^p := by
    rw [Nat.mul_comm p d, pow_mul]
    exact Nat.pow_le_pow_left hxlower p
  have hlower : p*d < (Nat.digits 10 (x^p)).length :=
    (Nat.lt_digits_length_iff (by decide) _).mpr hpow_lower
  have hfixed : (Nat.digits 10 (x^p)).length = p*d+1 := by omega
  by_cases hdz : d = 0
  · have hlt : x^p < 10^1 :=
      (Nat.digits_length_le_iff (by decide) _).mp (by rw [hfixed, hdz]; simp)
    have hge : 2^5 ≤ x^p :=
      (Nat.pow_le_pow_right (by decide) hp).trans (Nat.pow_le_pow_left (by omega) p)
    omega
  have htop : P.coeff d ≠ 0 := by
    change (digitPolynomial l).coeff d ≠ 0
    rw [coeff_digitPolynomial, List.getD_eq_getElem _ _ (by omega : d < l.length)]
    have h := Nat.getLast_digit_ne_zero 10 hxpos
    rw [List.getLast_eq_getElem] at h
    exact h
  have hdegLe : P.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    change (digitPolynomial l).coeff i = 0
    rw [coeff_digitPolynomial, List.getD_eq_default _ _ (by omega : l.length ≤ i)]
  have hdeg : P.natDegree = d := le_antisymm hdegLe (Polynomial.le_natDegree_of_ne_zero htop)
  have hzero : P.coeff 0 ≠ 0 := by
    change (digitPolynomial l).coeff 0 ≠ 0
    rw [coeff_digitPolynomial]
    have h : l.getD 0 0 = l.getD d 0 := by
      simpa only [d, Nat.sub_zero] using reflected_digit l hxPal hpos
    rw [h, ← coeff_digitPolynomial]
    exact htop
  have hprev : P.reverse = P := by
    ext i
    by_cases hi : i ≤ d
    · rw [Polynomial.coeff_reverse, hdeg, Polynomial.revAt_le hi]
      change (digitPolynomial l).coeff (d-i) = (digitPolynomial l).coeff i
      simp only [coeff_digitPolynomial]
      exact (reflected_digit l hxPal (by omega : i < l.length)).symm
    · have hlt : P.natDegree < i := by rw [hdeg]; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
        Polynomial.coeff_eq_zero_of_natDegree_lt (P.reverse_natDegree_le.trans_lt hlt)]
  have hpowDeg : (P^p).natDegree = p*d := by rw [Polynomial.natDegree_pow, hdeg]
  let raw := List.ofFn (fun i : Fin (p*d+1) => (P^p).coeff i.val)
  have hrawLen : raw.length = p*d+1 := by simp only [raw, List.length_ofFn]
  have hrawCoeff (i : ℕ) : raw.getD i 0 = (P^p).coeff i := by
    by_cases hi : i < raw.length
    · rw [List.getD_eq_getElem _ _ hi]
      simp only [raw, List.getElem_ofFn]
    · rw [List.getD_eq_default _ _ (by omega : raw.length ≤ i)]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hpowDeg]; omega)).symm
  have hrawPoly : digitPolynomial raw = P^p := by
    ext i
    rw [coeff_digitPolynomial, hrawCoeff]
  have hPval : P.eval 10 = x := by
    simpa only [P, l, Nat.ofDigits_digits] using eval_digitPolynomial l
  have hrawVal : Nat.ofDigits 10 raw = x^p := by
    rw [← eval_digitPolynomial, hrawPoly, Polynomial.eval_pow, hPval]
  have hpRev := reverse_pow_eq hprev p
  have hrawSymm : ∀ i < raw.length, raw.getD i 0 = raw.getD (raw.length-1-i) 0 := by
    intro i hi
    simp only [hrawCoeff, hrawLen, Nat.add_sub_cancel]
    have h := congrArg (fun Q : ℕ[X] => Q.coeff i) hpRev
    rw [Polynomial.coeff_reverse, hpowDeg, Polynomial.revAt_le (by omega : i ≤ p*d)] at h
    exact h.symm
  have hsmall := raw_coefficients_lt_ten raw hrawSymm (by rw [hrawVal, hfixed, hrawLen])
    (by rw [hrawVal]; exact hpPal)
  have htwo : 2*d < raw.length := by
    rw [hrawLen]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right d (by omega))
  have hbig : 10 ≤ (P^p).coeff (2*d) :=
    ((by decide : 10 ≤ (5 : ℕ).choose 2).trans (Nat.choose_le_choose 2 hp)).trans
      (choose_two_le_coeff_pow (by omega) (by omega) hzero htop)
  have hlt := hsmall (2*d) htwo
  rw [hrawCoeff] at hlt
  omega

end A083753Symmetric

/-- The odd-length exclusion for nonpalindromic roots. -/
def H1 : Prop := ∀ x p : ℕ, 1 < x → p.Prime → 5 ≤ p →
  Odd (Nat.digits 10 (x ^ p)).length →
  ¬ IsDecimalPalindrome x → ¬ IsDecimalPalindrome (x ^ p)

/-- The odd-length exclusion for palindromic roots whose power gains digits
beyond the length of its raw reciprocal-polynomial coefficients. -/
def H2 : Prop := ∀ x p : ℕ, 1 < x → p.Prime → 5 ≤ p →
  Odd (Nat.digits 10 (x ^ p)).length → IsDecimalPalindrome x →
  p * ((Nat.digits 10 x).length - 1) + 1 < (Nat.digits 10 (x ^ p)).length →
  ¬ IsDecimalPalindrome (x ^ p)

theorem main : H1 → H2 → OMA.R_OeisA83753_conjecture_R1.H1 := by
  intro h₁ h₂ x p hx hp hp5 hodd
  by_cases hroot : IsDecimalPalindrome x
  · intro hpower
    have hroot' : (Nat.digits 10 x).reverse = Nat.digits 10 x := Eq.symm hroot
    have hpower' : (Nat.digits 10 (x ^ p)).reverse = Nat.digits 10 (x ^ p) := Eq.symm hpower
    have hgain := A083753Symmetric.palindromic_pow_length_gain hx hp5 hroot' hpower'
    exact h₂ x p hx hp hp5 hodd hroot hgain hpower
  · exact h₁ x p hx hp hp5 hodd hroot

end OMA.R_OeisA83753_conjecture_R1_H1_R1
