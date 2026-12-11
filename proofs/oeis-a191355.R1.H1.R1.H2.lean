import OMAReductions.R_oeis_a191355_R1_H1_R1
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Palindrome
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PalindromicCoefficients

open scoped Polynomial
open Polynomial

/-- The `natDegree + 1` coefficients, ordered from constant to leading. -/
def coefficientList (p : ℕ[X]) : List ℕ := List.ofFn fun i : Fin (p.natDegree + 1) => p.coeff i

private theorem ofDigits_ofFn (b : ℕ) {n : ℕ} (f : Fin n → ℕ) :
    Nat.ofDigits b (List.ofFn f) = ∑ i : Fin n, f i * b ^ (i : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl

theorem ofDigits_coefficientList (b : ℕ) (p : ℕ[X]) :
    Nat.ofDigits b (coefficientList p) = p.eval b := by
  have hpoly : p = ∑ i : Fin (p.natDegree + 1), monomial i (p.coeff i) := calc
    p = Polynomial.ofFn (p.natDegree + 1) (Polynomial.toFn (p.natDegree + 1) p) :=
      (Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_self _)).symm
    _ = _ := by simp [Polynomial.ofFn_eq_sum_monomial, Polynomial.toFn]
  have h := congrArg (Polynomial.eval b) hpoly
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial] at h
  exact (ofDigits_ofFn b _).trans h.symm

theorem palindrome_coefficientList {p : ℕ[X]} (hp : p.reverse = p) :
    (coefficientList p).Palindrome := by
  apply List.Palindrome.of_reverse_eq
  apply List.ext_getElem List.length_reverse
  intro i hi h'i
  rw [List.getElem_reverse]
  simp only [coefficientList, List.length_ofFn, List.getElem_ofFn, Nat.add_sub_cancel]
  have hle : i ≤ p.natDegree := by
    have h : i < p.natDegree+1 := by simpa [coefficientList] using h'i
    omega
  have h := congrArg (fun q : ℕ[X] => q.coeff i) hp
  simpa [Polynomial.coeff_reverse, revAt_le hle] using h

/-- Evaluating a nonzero self-reciprocal polynomial with no carries gives a palindrome. -/
theorem palindromic_eval_of_coeff_lt {b : ℕ} {p : ℕ[X]} (hb : 1 < b) (hp : p ≠ 0)
    (hrev : p.reverse = p) (hsmall : ∀ i ≤ p.natDegree, p.coeff i < b) :
    (Nat.digits b (p.eval b)).Palindrome := by
  have hdigits := Nat.digits_ofDigits b hb (coefficientList p) (by
    intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact hsmall i (by have := i.isLt; omega)) (by
    intro hne
    rw [List.getLast_eq_getElem hne]
    simp only [coefficientList, List.length_ofFn, List.getElem_ofFn, Nat.add_sub_cancel,
      Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp)
  rw [ofDigits_coefficientList] at hdigits
  rw [hdigits]
  exact palindrome_coefficientList hrev

end PalindromicCoefficients

namespace PalindromicCoefficients

open scoped Polynomial
open Polynomial

private def wt (i : Fin 4) : ℕ := if i = 0 ∨ i = 3 then 1 else 3

private def exponent (r q : ℕ) (u : Fin 4 × Fin 4) : ℕ := u.1.val*r + u.2.val*q

private def fiber (r q d : ℕ) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun u => exponent r q u = d

private theorem mem_fiber {r q d : ℕ} {u : Fin 4 × Fin 4} :
    u ∈ fiber r q d ↔ exponent r q u = d := by simp [fiber]

private theorem wt_le (i : Fin 4) : wt i ≤ 3 := by unfold wt; split <;> decide

private theorem binomial_cube (r : ℕ) :
    ((1 : ℕ[X]) + X^r)^3 = ∑ i : Fin 4, monomial (i.val*r) (wt i) := by
  simp [Fin.sum_univ_succ, wt, ← Polynomial.C_mul_X_pow_eq_monomial]
  ring

private theorem pair_cube_coeff (r q d : ℕ) :
    (((1 + (X : ℕ[X])^r) * (1 + X^q)) ^ 3).coeff d =
      ∑ u ∈ fiber r q d, wt u.1 * wt u.2 := by
  rw [mul_pow, binomial_cube, binomial_cube, Finset.sum_mul_sum, ← Finset.sum_product']
  simp only [Finset.univ_product_univ, Polynomial.monomial_mul_monomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, fiber, Finset.sum_filter, exponent, eq_comm]

private theorem no_short_collision (r q i j k l : ℕ) (hr : 0 < r) (hq : r < q)
    (hne : q ≠ 2*r) (hik : i < k) (hshort : k ≤ i+2)
    (heq : i*r+j*q = k*r+l*q) : False := by
  have hi : i*r < k*r := Nat.mul_lt_mul_of_pos_right hik hr
  have hj : l < j := by
    by_contra! h
    have := Nat.mul_le_mul_right q h
    omega
  have hdiff : (k-i)*r = (j-l)*q := by
    rw [Nat.sub_mul, Nat.sub_mul]
    omega
  have hmax := Nat.mul_le_mul_right r (show k-i ≤ 2 by omega)
  have hstep : j-l = 1 := by
    by_contra! hn
    have := Nat.mul_le_mul_right q (show 2 ≤ j-l by omega)
    omega
  rw [hstep, one_mul] at hdiff
  have hwide : k-i=2 := by
    by_contra! hx
    have := Nat.mul_le_mul_right r (show k-i ≤ 1 by omega)
    omega
  rw [hwide] at hdiff
  exact hne hdiff.symm

private theorem collision_end (r q : ℕ) (hr : 0 < r) (hq : r < q) (hne : q ≠ 2*r)
    (u v : Fin 4 × Fin 4) (h : exponent r q u = exponent r q v) (hd : u ≠ v) :
    u.1 = 0 ∨ u.1 = 3 := by
  by_contra! hn
  have h0 : u.1.val ≠ 0 := fun h => hn.1 (Fin.eq_of_val_eq h)
  have h3 : u.1.val ≠ 3 := fun h => hn.2 (Fin.eq_of_val_eq h)
  have hlt : u.1.val < 4 := u.1.isLt
  have hlt' : v.1.val < 4 := v.1.isLt
  unfold exponent at h
  rcases Nat.lt_trichotomy u.1.val v.1.val with he | he | he
  · exact no_short_collision r q _ _ _ _ hr hq hne he (by omega) h
  · have hm : u.2.val*q = v.2.val*q := by rwa [he, Nat.add_left_cancel_iff] at h
    exact hd (Prod.ext (Fin.eq_of_val_eq he)
      (Fin.eq_of_val_eq (Nat.eq_of_mul_eq_mul_right (by omega) hm)))
  · exact no_short_collision r q _ _ _ _ hr hq hne he (by omega) h.symm

/-- Four symmetric ones give a carry-free cube except when the larger of the two
positive factor exponents is double the smaller. -/
theorem four_ones_cube_coeff_lt {r q : ℕ} (hr : 0 < r) (hq : r < q) (hne : q ≠ 2*r)
    (d : ℕ) : (((1 + (X : ℕ[X])^r) * (1 + X^q)) ^ 3).coeff d < 10 := by
  rw [pair_cube_coeff]
  let t := fiber r q d
  change (∑ u ∈ t, wt u.1 * wt u.2) < 10
  by_cases ht : t.card ≤ 1
  · have hb : (∑ u ∈ t, wt u.1 * wt u.2) ≤ ∑ _ ∈ t, (9 : ℕ) := by
      apply Finset.sum_le_sum
      intro u _
      exact Nat.mul_le_mul (wt_le u.1) (wt_le u.2)
    simp only [Finset.sum_const, Nat.nsmul_eq_mul] at hb
    omega
  · have hagree {a b} (ha : a ∈ t) (hb : b ∈ t) : exponent r q a = exponent r q b :=
      (mem_fiber.mp ha).trans (mem_fiber.mp hb).symm
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < t.card)
    have hend : ∀ u ∈ t, u.1 = 0 ∨ u.1 = 3 := by
      intro u hu
      by_cases he : u = a
      · subst u
        exact collision_end r q hr hq hne a b (hagree ha hb) hab
      · exact collision_end r q hr hq hne u a (hagree hu ha) he
    have hc : t.card ≤ 2 := by
      have h := Finset.card_le_card_of_injOn (s := t) (t := ({0,3} : Finset (Fin 4))) Prod.fst
        (fun a ha => by simpa using hend a ha) ?_
      · simpa using h
      · intro a ha b hb he
        have hs : a.2.val * q = b.2.val * q := by
          have h := hagree ha hb
          unfold exponent at h
          rw [he] at h
          exact Nat.add_left_cancel h
        exact Prod.ext he (Fin.eq_of_val_eq (Nat.eq_of_mul_eq_mul_right (by omega) hs))
    have hs : (∑ u ∈ t, wt u.1 * wt u.2) ≤ ∑ _ ∈ t, (3 : ℕ) := by
      apply Finset.sum_le_sum
      intro u hu
      have hw : wt u.1 = 1 := if_pos (hend u hu)
      simpa only [hw, one_mul] using wt_le u.2
    simp only [Finset.sum_const, Nat.nsmul_eq_mul] at hs
    omega

end PalindromicCoefficients

namespace A191355PatternProof

open Polynomial
open scoped Polynomial
open OMA.S_oeis_a191355

private theorem pal_of_eval {p : ℕ[X]} {n : ℕ} (hval : p.eval 10 = n) (hn : n ≠ 0)
    (hr : p.reverse = p) (hroot : ∀ i, p.coeff i < 10) (hcube : ∀ i, (p^3).coeff i < 10) :
    IsPal n ∧ IsPal (n^3) := by
  have hp : p ≠ 0 := by
    rintro rfl
    exact hn (by simpa using hval.symm)
  have hrev : (p^3).reverse = p^3 := by simp [pow_succ, hr]
  have h₁ := PalindromicCoefficients.palindromic_eval_of_coeff_lt
    (b := 10) (by decide) hp hr (fun i _ => hroot i)
  have h₂ := PalindromicCoefficients.palindromic_eval_of_coeff_lt
    (b := 10) (by decide) (pow_ne_zero 3 hp) hrev (fun i _ => hcube i)
  rw [hval] at h₁
  rw [Polynomial.eval_pow, hval] at h₂
  exact ⟨h₁.reverse_eq, h₂.reverse_eq⟩

private theorem binomial_reverse (r : ℕ) :
    ((1 : ℕ[X]) + X^r).reverse = 1 + X^r := by
  have hdeg : ((1 : ℕ[X]) + X^r).natDegree = r := by
    change (C (1 : ℕ) + X^r).natDegree = r
    rw [natDegree_C_add, natDegree_X_pow]
  rw [Polynomial.reverse, hdeg, reflect_add, reflect_one, reflect_monomial,
    revAt_le le_rfl, Nat.sub_self, pow_zero, add_comm]

private theorem binomial_coeff (r d : ℕ) : ((1 : ℕ[X]) + X^r).coeff d < 10 := by
  simp only [coeff_add, coeff_one, coeff_X_pow]
  split_ifs <;> omega

private theorem binomial_cube_coeff (r d : ℕ) (hr : 0 < r) :
    (((1 : ℕ[X]) + X^r)^3).coeff d < 10 := by
  have hex : ((1 : ℕ[X]) + X^r)^3 =
      X^(3*r) + C 3 * X^(2*r) + C 3 * X^r + 1 := by
    simp only [pow_mul', map_ofNat]
    ring
  rw [hex]
  simp only [coeff_add, coeff_one, coeff_X_pow, C_mul_X_pow_eq_monomial, coeff_monomial]
  split_ifs <;> omega

private theorem trinomial_reverse {r : ℕ} (hr : 0 < r) :
    ((X : ℕ[X])^(2*r) + X^r + 1).reverse = X^(2*r) + X^r + 1 := by
  have hdeg : ((X : ℕ[X])^(2*r) + X^r + 1).natDegree = 2*r := by
    change ((X : ℕ[X])^(2*r) + X^r + C 1).natDegree = 2*r
    rw [natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp only [natDegree_X_pow]
      omega
  rw [Polynomial.reverse, hdeg, reflect_add, reflect_add, reflect_one,
    reflect_monomial, reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero,
    revAt_le (show r ≤ 2*r by omega), show 2*r-r=r by omega]
  ac_rfl

private theorem trinomial_cube_coeff {r : ℕ} (hr : 0 < r) (d : ℕ) :
    (((X : ℕ[X])^(2*r) + X^r + 1)^3).coeff d < 10 := by
  have hex : ((X : ℕ[X])^(2*r) + X^r + 1)^3 =
      X^(6*r) + C 3 * X^(5*r) + C 6 * X^(4*r) + C 7 * X^(3*r) +
        C 6 * X^(2*r) + C 3 * X^r + 1 := by
    simp only [pow_mul', map_ofNat]
    ring
  rw [hex]
  simp only [coeff_add, coeff_one, coeff_X_pow, C_mul_X_pow_eq_monomial, coeff_monomial]
  split_ifs <;> omega

private theorem four_root_coeff (r q d : ℕ) :
    (((1 : ℕ[X]) + X^r) * (1 + X^q)).coeff d < 10 := by
  have hex : ((1 : ℕ[X]) + X^r) * (1 + X^q) = X^(r+q) + X^q + X^r + 1 := by
    rw [pow_add]; ring
  rw [hex]
  simp only [coeff_add, coeff_one, coeff_X_pow]
  split_ifs <;> omega

private theorem two_pattern {s : ℕ} (hs : 1 ≤ s) :
    IsPal (10^s + 1) ∧ IsPal ((10^s + 1)^3) := by
  apply pal_of_eval (p := (1 : ℕ[X]) + X^s)
  · simp [Nat.add_comm]
  · exact Nat.succ_ne_zero _
  · exact binomial_reverse s
  · exact binomial_coeff s
  · exact fun d => binomial_cube_coeff s d hs

private theorem three_pattern {s : ℕ} (hs : 1 ≤ s) (heven : s % 2 = 0) :
    IsPal (10^s + 10^(s/2) + 1) ∧ IsPal ((10^s + 10^(s/2) + 1)^3) := by
  let r := s/2
  have hr : 0 < r := by dsimp [r]; omega
  have hsr : 2*r = s := by dsimp [r]; omega
  apply pal_of_eval (p := (X : ℕ[X])^(2*r) + X^r + 1)
  · simp [hsr, r]
  · exact Nat.succ_ne_zero _
  · exact trinomial_reverse hr
  · intro d
    simp only [coeff_add, coeff_one, coeff_X_pow]
    split_ifs <;> omega
  · exact trinomial_cube_coeff hr

private theorem four_pattern {s u : ℕ} (hu : 1 ≤ u) (hlt : 2*u < s) (hne : s ≠ 3*u) :
    IsPal (10^s + 10^(s-u) + 10^u + 1) ∧ IsPal ((10^s + 10^(s-u) + 10^u + 1)^3) := by
  let q := s-u
  have hsum : u+q=s := by dsimp [q]; omega
  have huq : u < q := by dsimp [q]; omega
  have h2u : q ≠ 2*u := by dsimp [q]; omega
  apply pal_of_eval (p := ((1 : ℕ[X]) + X^u) * (1 + X^q))
  · simp only [eval_mul, eval_add, eval_one, eval_pow, eval_X]
    have hpow : (10:ℕ)^s = 10^u * 10^q := by rw [← pow_add, hsum]
    change (1+10^u)*(1+10^q) = 10^s + 10^q + 10^u + 1
    rw [hpow]
    ring
  · exact Nat.succ_ne_zero _
  · rw [reverse_mul_of_domain, binomial_reverse, binomial_reverse]
  · exact four_root_coeff u q
  · exact PalindromicCoefficients.four_ones_cube_coeff_lt hu huq h2u

end A191355PatternProof

theorem OMA.solution : OMA.R_oeis_a191355_R1_H1_R1.H2 := by
  intro span hs k hk
  rcases A191355Patterns.mem_candidates.mp hk with rfl | ⟨heven,rfl⟩ | ⟨u,hu,hlt,hne,rfl⟩
  · exact A191355PatternProof.two_pattern hs
  · exact A191355PatternProof.three_pattern hs heven
  · exact A191355PatternProof.four_pattern hu hlt hne
