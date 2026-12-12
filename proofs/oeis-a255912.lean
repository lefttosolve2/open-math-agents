import OMAStatements.S_oeis_a255912
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.IntUnitsPower
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Euler-number transform is 5 modulo 100

Source: https://oeis.org/A255912 (Paul D. Hanna).

For each finite degree bound, choose an odd multiple of 25 containing the odd
part of a sufficiently large factorial. A finite alternating sum of fourth
powers of odd integers approximates the Euler logarithmic coefficients with
an explicitly divisible error. Its generating function is an integral product
of geometric and linear factors. Factorial divisibility shows that exponentiating
the error changes coefficients only by integral multiples of 100. Finally,
periodic cancellation reduces the product modulo 100 to 25 factors, and a
finite polynomial identity gives (1 + 4 X) / (1 - X).
-/

section

open scoped BigOperators

namespace OEISA255912Proof

abbrev E := OMA.S_oeis_a255912.E
abbrev a := OMA.S_oeis_a255912.a

def q28 (M k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range M, (-1 : ℤ)^j * ((2*j+1 : ℕ) : ℤ)^(4*k)

noncomputable def q36 (j : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (((2*j+1 : ℕ) : ℤ)^4)^n

noncomputable def q61 (j : ℕ) : PowerSeries ℤ :=
  1 - PowerSeries.C (((2*j+1 : ℕ) : ℤ)^4) * PowerSeries.X

noncomputable def q1 (M : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range M, if Even j then q36 j else q61 j

end OEISA255912Proof

end

section

namespace OEISA255912Proof

/-- The odd part of a factorial large enough for every required finite degree. -/
def q7 (N : ℕ) : ℕ := ordCompl[2] ((4 * N).factorial)

def q9 (N : ℕ) : ℕ := 25 * q7 N

def q20 (N : ℕ) : ℕ := 4 * q9 N

theorem q85 (N : ℕ) : 0 < q7 N :=
  Nat.ordCompl_pos 2 (Nat.factorial_ne_zero _)

theorem q86 (N : ℕ) : Odd (q7 N) := by
  apply Nat.not_even_iff_odd.mp
  intro h
  exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.factorial_ne_zero _) h.two_dvd

theorem q102 (N : ℕ) : 0 < q9 N :=
  Nat.mul_pos (by norm_num) (q85 N)

theorem q88 (N : ℕ) : Odd (q9 N) :=
  (show Odd (25 : ℕ) by decide).mul (q86 N)

theorem q111 (N : ℕ) : 0 < q20 N :=
  Nat.mul_pos (by norm_num) (q102 N)

theorem q108 (N : ℕ) : q20 N = 100 * q7 N := by
  unfold q20 q9
  ring

theorem q94 (N : ℕ) :
    2 ^ ((4 * N).factorial.factorization 2) * q7 N = (4 * N).factorial :=
  Nat.ordProj_mul_ordCompl_eq_self _ 2

theorem q49 (N l : ℕ) (hl : 1 ≤ l) (hln : l ≤ 4 * N) :
    ordCompl[2] l ∣ q7 N :=
  Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.dvd_factorial hl hln) 2

theorem q106 (N l : ℕ) (hl : 1 ≤ l) (hln : l ≤ 2 * N) :
    l ∣ 2 ^ (2 * l - 2) * q9 N := by
  by_cases hl1 : l = 1
  · simp [hl1]
  have he : l.factorization 2 ≤ 2 * l - 2 := by
    have h := Nat.factorization_lt 2 (show l ≠ 0 by omega)
    omega
  have ho : ordCompl[2] l ∣ q9 N :=
    dvd_mul_of_dvd_right (q49 N l hl (by omega)) 25
  have h := mul_dvd_mul (Nat.pow_dvd_pow 2 he) ho
  simpa only [Nat.ordProj_mul_ordCompl_eq_self] using h

theorem q54 (N j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ N) :
    j.factorial ∣ 100 ^ (j - 1) * q7 N ^ j := by
  by_cases hj1 : j = 1
  · simp [hj1]
  have he : j.factorial.factorization 2 ≤ 2 * (j - 1) := by
    have h := Nat.factorization_factorial_le_div_pred Nat.prime_two j
    norm_num at h
    omega
  have hp : 2 ^ (j.factorial.factorization 2) ∣ 100 ^ (j - 1) := by
    calc
      2 ^ (j.factorial.factorization 2) ∣ 2 ^ (2 * (j - 1)) := Nat.pow_dvd_pow 2 he
      _ = 4 ^ (j - 1) := by rw [pow_mul]; norm_num
      _ ∣ 100 ^ (j - 1) := pow_dvd_pow_of_dvd (by norm_num : (4 : ℕ) ∣ 100) _
  have ho : ordCompl[2] j.factorial ∣ q7 N ^ j := by
    apply dvd_trans (Nat.ordCompl_dvd_ordCompl_of_dvd
      (Nat.factorial_dvd_factorial (show j ≤ 4 * N by omega)) 2)
    exact dvd_pow_self _ (show j ≠ 0 by omega)
  have h := mul_dvd_mul hp ho
  simpa only [Nat.ordProj_mul_ordCompl_eq_self] using h

theorem q55 (N j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ N) :
    ∃ z : ℤ, (q20 N : ℚ) ^ j / (j.factorial : ℚ) = 100 * z := by
  obtain ⟨z, hz⟩ := q54 N j hj hjn
  refine ⟨z, ?_⟩
  have hf : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  apply (div_eq_iff hf).mpr
  have hzq : (100 : ℚ) ^ (j - 1) * (q7 N : ℚ) ^ j = (j.factorial : ℚ) * z := by
    exact_mod_cast hz
  rw [q108, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
  have hj' : j = (j - 1) + 1 := by omega
  have hpow : (100 : ℚ) ^ j = 100 * (100 : ℚ) ^ (j - 1) := by
    conv_lhs => rw [hj', pow_succ]
    ring
  calc
    (100 : ℚ) ^ j * (q7 N : ℚ) ^ j =
        100 * ((100 : ℚ) ^ (j - 1) * (q7 N : ℚ) ^ j) := by
          rw [hpow]
          ring
    _ = 100 * ((j.factorial : ℚ) * z) := by rw [hzq]
    _ = _ := by push_cast; ring

theorem q72 (M k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hd : l ∣ 2 ^ (2 * l - 2) * M) :
    (4 * (M : ℤ) * k) ∣
      ((4 * k).choose (2 * l) : ℤ) * 2 ^ (2 * l - 1) * (M : ℤ) ^ (2 * l) := by
  obtain ⟨z, hz⟩ := hd
  have hz' : (2 : ℤ) ^ (2 * l - 2) * (M : ℤ) = (l : ℤ) * z := by
    exact_mod_cast hz
  have hchoose := Nat.add_one_mul_choose_eq (4 * k - 1) (2 * l - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ 4 * k by omega),
    Nat.sub_add_cancel (show 1 ≤ 2 * l by omega)] at hchoose
  have hc0 : (4 * (k : ℤ)) * ((4 * k - 1).choose (2 * l - 1) : ℤ) =
      ((4 * k).choose (2 * l) : ℤ) * (2 * l) := by
    exact_mod_cast hchoose
  have hc : (l : ℤ) * ((4 * k).choose (2 * l) : ℤ) =
      2 * (k : ℤ) * ((4 * k - 1).choose (2 * l - 1) : ℤ) := by nlinarith
  refine ⟨((4 * k - 1).choose (2 * l - 1) : ℤ) * z * (M : ℤ) ^ (2 * l - 2), ?_⟩
  apply mul_left_cancel₀ (show (l : ℤ) ≠ 0 by omega)
  have he1 : 2 * l - 1 = (2 * l - 2) + 1 := by omega
  have he2 : 2 * l = (2 * l - 2) + 2 := by omega
  calc
    (l : ℤ) * (((4 * k).choose (2 * l) : ℤ) * 2 ^ (2 * l - 1) * (M : ℤ) ^ (2 * l)) =
        ((l : ℤ) * ((4 * k).choose (2 * l) : ℤ)) *
          2 ^ ((2 * l - 2) + 1) * (M : ℤ) ^ ((2 * l - 2) + 2) := by
      rw [← he1, ← he2]
      ring
    _ = (2 * (k : ℤ) * ((4 * k - 1).choose (2 * l - 1) : ℤ)) *
        ((2 : ℤ) ^ (2 * l - 2) * 2) * ((M : ℤ) ^ (2 * l - 2) * (M : ℤ)^2) := by
      rw [hc, pow_succ, pow_add]
    _ = (4 * (M : ℤ) * k) *
        (((4 * k - 1).choose (2 * l - 1) : ℤ) *
          ((2 : ℤ) ^ (2 * l - 2) * M) * (M : ℤ) ^ (2 * l - 2)) := by ring
    _ = _ := by rw [hz']; ring

end OEISA255912Proof

end

section

open scoped BigOperators
open PowerSeries

namespace OEISA255912Proof

theorem q64 (D : PowerSeries ℚ) (hD : coeff 0 D = 0) (n : ℕ) :
    coeff n ((exp ℚ).subst D) =
      ∑ j ∈ Finset.range (n + 1), coeff n (D ^ j) / (j.factorial : ℚ) := by
  have hD' : D.constantCoeff = 0 := by simpa using hD
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hD')]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · apply Finset.sum_congr rfl
    intro j hj
    simp [coeff_exp, smul_eq_mul, div_eq_mul_inv, mul_comm]
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra h
    have hnj : n < j := by omega
    have hz : coeff n (D ^ j) = 0 :=
      coeff_of_lt_order n (lt_of_lt_of_le (by exact_mod_cast hnj)
        (le_order_pow_of_constantCoeff_eq_zero j hD'))
    exact hj (by simp [hz])

noncomputable def q2 (c : ℕ) (H : PowerSeries ℤ) : PowerSeries ℚ :=
  C (c : ℚ) * PowerSeries.map (Int.castRingHom ℚ) H

theorem q30 (c n j : ℕ) (H : PowerSeries ℤ) :
    coeff n ((q2 c H)^j) =
      (c : ℚ)^j * ((coeff n (H^j) : ℤ) : ℚ) := by
  have hp : (q2 c H)^j =
      C ((c : ℚ)^j) * PowerSeries.map (Int.castRingHom ℚ) (H^j) := by
    simp only [q2, mul_pow, map_pow]
  rw [hp, coeff_C_mul, coeff_map]
  rfl

theorem q27 {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, ∃ z : ℤ, f i = 100 * (z : ℚ)) :
    ∃ z : ℤ, ∑ i ∈ s, f i = 100 * (z : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z, hz⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨w, hw⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨z + w, ?_⟩
    rw [Finset.sum_insert hi, hz, hw]
    push_cast
    ring

theorem q50 (N n : ℕ) (hn : n ≤ N) (H : PowerSeries ℤ)
    (hH : coeff 0 H = 0) :
    ∃ z : ℤ, coeff n ((exp ℚ).subst (q2 (q20 N) H) - 1) =
      100 * (z : ℚ) := by
  have hD : coeff 0 (q2 (q20 N) H) = 0 := by
    rw [q2, coeff_C_mul, coeff_map]
    change (q20 N : ℚ) * ((coeff 0 H : ℤ) : ℚ) = 0
    rw [hH]
    simp
  rw [map_sub, q64 _ hD]
  by_cases hn0 : n = 0
  · subst n
    refine ⟨0, ?_⟩
    simp
  · have he : coeff n (1 : PowerSeries ℚ) = 0 := by simp [coeff_one, hn0]
    rw [he, sub_zero]
    apply q27
    intro j hj
    have hjn : j ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
    by_cases hj0 : j = 0
    · subst j
      exact ⟨0, by simp [he]⟩
    · obtain ⟨z, hz⟩ := q55 N j (by omega) (hjn.trans hn)
      refine ⟨z * coeff n (H^j), ?_⟩
      rw [q30]
      calc
        (q20 N : ℚ)^j * ((coeff n (H^j) : ℤ) : ℚ) / (j.factorial : ℚ) =
            ((q20 N : ℚ)^j / (j.factorial : ℚ)) * ((coeff n (H^j) : ℤ) : ℚ) := by ring
        _ = 100 * (z * coeff n (H^j) : ℤ) := by rw [hz]; push_cast; ring

theorem q53 (N n : ℕ) (hn : n ≤ N) (R H : PowerSeries ℤ)
    (hH : coeff 0 H = 0) :
    ∃ z : ℤ,
      coeff n (PowerSeries.map (Int.castRingHom ℚ) R *
        (exp ℚ).subst (q2 (q20 N) H)) =
          ((coeff n R : ℤ) : ℚ) + 100 * (z : ℚ) := by
  have hs : ∃ z : ℤ,
      coeff n (PowerSeries.map (Int.castRingHom ℚ) R *
        ((exp ℚ).subst (q2 (q20 N) H) - 1)) = 100 * (z : ℚ) := by
    rw [coeff_mul]
    apply q27
    intro p hp
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    obtain ⟨z, hz⟩ := q50 N p.2 (by omega) H hH
    refine ⟨coeff p.1 R * z, ?_⟩
    rw [hz, coeff_map]
    simp only [Int.coe_castRingHom]
    push_cast
    ring
  obtain ⟨z, hz⟩ := hs
  refine ⟨z, ?_⟩
  simp only [mul_sub, mul_one, map_sub, coeff_map, Int.coe_castRingHom] at hz
  linarith

end OEISA255912Proof

end

section

open scoped BigOperators
open Finset PowerSeries

namespace OEISA255912Proof

def q0 (n : ℕ) : ℤ := (-1)^n * E n

lemma q81 : q0 0 = 1 := by
  simp [q0, E, OMA.S_oeis_a255912.E]

lemma q82 (n : ℕ) :
    q0 (n+1) = -∑ k ∈ range (n+1),
      ((2*(n+1)).choose (2*k) : ℤ) * q0 k := by
  unfold q0
  unfold E
  rw [OMA.S_oeis_a255912.E.eq_2 n]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => (-1:ℤ)^(n+1) *
    ((-1)^(n+1-k+1) * ((2*(n+1)).choose (2*k) : ℤ) * OMA.S_oeis_a255912.E k))]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n+1 := by have := mem_range.mp hk; omega
  have hs : (-1:ℤ)^(n+1) * (-1)^(n+1-k+1) = -((-1)^k) := by
    rw [← pow_add]
    have hidx : n+1+(n+1-k+1) = 2*(n+1-k)+k+1 := by omega
    rw [hidx, pow_add, pow_add, pow_mul]
    norm_num
  calc
    (-1:ℤ)^(n+1) * ((-1)^(n+1-k+1) *
        ((2*(n+1)).choose (2*k) : ℤ) * E k) =
      ((-1)^(n+1) * (-1)^(n+1-k+1)) *
        ((2*(n+1)).choose (2*k) : ℤ) * E k := by ring
    _ = -(((2*(n+1)).choose (2*k) : ℤ) * ((-1)^k * E k)) := by rw [hs]; ring

lemma q51 (n : ℕ) :
    (∑ k ∈ range (n+1), ((2*n).choose (2*k) : ℤ) * q0 k) =
      if n=0 then 1 else 0 := by
  cases n with
  | zero => simp [q81]
  | succ n =>
    rw [sum_range_succ]
    simp only [Nat.choose_self, Int.natCast_one, one_mul, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte]
    rw [q82]
    ring

noncomputable def q18 (x : ℚ) : PowerSeries ℚ := rescale x (PowerSeries.exp ℚ)
noncomputable def q65 : PowerSeries ℚ := C (1/2) * (q18 1 + q18 (-1))
noncomputable def q52 : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then (q0 (n/2) : ℚ)/(n.factorial : ℚ) else 0
noncomputable def q6 (n : ℕ) (f : PowerSeries ℚ) : ℚ :=
  (n.factorial : ℚ) * coeff n f

lemma q77 (n : ℕ) (f g : PowerSeries ℚ) :
    q6 n (f+g) = q6 n f + q6 n g := by
  simp [q6, mul_add]

lemma q63 (n : ℕ) (c : ℚ) (f : PowerSeries ℚ) :
    q6 n (C c * f) = c * q6 n f := by
  simp [q6, coeff_C_mul, mul_left_comm]

lemma q21 (n : ℕ) (x : ℚ) : q6 n (q18 x) = x^n := by
  simp [q6, q18, PowerSeries.coeff_exp]
  field_simp

lemma q24 (n : ℕ) : q6 (2*n) q52 = (q0 n : ℚ) := by
  simp [q6, q52, Nat.even_mul, Nat.mul_div_right]
  field_simp

lemma q37 (n : ℕ) : q6 (2*n+1) q52 = 0 := by
  simp [q6, q52, Nat.even_add, Nat.even_mul]

lemma q56 (n : ℕ) : q6 (2*n) q65 = 1 := by
  rw [q65, q63, q77, q21, q21]
  norm_num [pow_mul]

lemma q92 (n : ℕ) : q6 (2*n+1) q65 = 0 := by
  rw [q65, q63, q77, q21, q21]
  simp [pow_add, pow_mul]

lemma q97 (n : ℕ) (f g : PowerSeries ℚ) :
    q6 n (f*g) = ∑ k ∈ range (n+1),
      (n.choose k : ℚ) * q6 k f * q6 (n-k) g := by
  simp only [q6, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hchoose : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n-k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [← hchoose]
  ring

lemma q31 {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ k ∈ range (2*n), f k = ∑ k ∈ range n, (f (2*k) + f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ]
    simp only [add_assoc]

lemma q100 : q65 * q52 = 1 := by
  apply PowerSeries.ext
  intro m
  apply (mul_left_cancel₀ (show (m.factorial : ℚ) ≠ 0 by positivity))
  change q6 m (q65*q52) = q6 m 1
  rw [mul_comm q65, q97]
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [sum_range_succ, q31]
    simp only [q24, q37, mul_zero, zero_mul, add_zero]
    have hterm : ∀ k ∈ range n,
        ((2*n).choose (2*k) : ℚ) * (q0 k : ℚ) * q6 (2*n-2*k) q65 =
        ((2*n).choose (2*k) : ℚ) * (q0 k : ℚ) := by
      intro k hk
      rw [show 2*n-2*k = 2*(n-k) by omega, q56, mul_one]
    rw [sum_congr rfl hterm]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, q56 0,
      mul_one]
    rw [show (∑ x ∈ range n, ((2*n).choose (2*x) : ℚ) * (q0 x : ℚ)) +
        (q0 n : ℚ) = ∑ x ∈ range (n+1),
          ((2*n).choose (2*x) : ℚ) * (q0 x : ℚ) by
        rw [sum_range_succ]; simp]
    have hc := congrArg (Int.castRingHom ℚ) (q51 n)
    by_cases hn : n=0
    · simpa [q6, coeff_one, hn] using hc
    · simpa [q6, coeff_one, Nat.mul_eq_zero, hn] using hc
  · rw [show 2*n+1+1 = 2*(n+1) by omega, q31]
    have hterm : ∀ k ∈ range (n+1),
        (((2*n+1).choose (2*k) : ℚ) * q6 (2*k) q52 * q6 (2*n+1-2*k) q65 +
        ((2*n+1).choose (2*k+1) : ℚ) * q6 (2*k+1) q52 * q6 (2*n+1-(2*k+1)) q65) = 0 := by
      intro k hk
      have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [show 2*n+1-2*k = 2*(n-k)+1 by omega, q92, q37]
      ring
    rw [sum_eq_zero hterm]
    simp [q6, coeff_one]

lemma q107 : q18 0 = 1 := by simp [q18]

lemma q103 (x y : ℚ) : q18 x * q18 y = q18 (x+y) :=
  PowerSeries.exp_mul_exp_eq_exp_add x y

noncomputable def q13 (M : ℕ) : PowerSeries ℚ :=
  ∑ j ∈ range M, C ((-1:ℚ)^j) * q18 (2*j+1)

lemma q76 (M : ℕ) :
    (q18 1 + q18 (-1)) * q13 M = 1-C ((-1:ℚ)^M)*q18 (2*M) := by
  induction M with
  | zero => simp [q13, q107]
  | succ M ih =>
    rw [q13, sum_range_succ]
    change (q18 1 + q18 (-1)) *
      (q13 M + C ((-1:ℚ)^M)*q18 (2*M+1)) = _
    rw [mul_add, ih]
    have he : (q18 1 + q18 (-1)) * (C ((-1:ℚ)^M)*q18 (2*M+1)) =
        C ((-1:ℚ)^M) * (q18 (2*(M+1)) + q18 (2*M)) := by
      calc
        _ = C ((-1:ℚ)^M) * (q18 1 * q18 (2*M+1) + q18 (-1) * q18 (2*M+1)) := by ring
        _ = _ := by rw [q103, q103]; congr 2 <;> congr 1 <;> ring
    rw [he]
    simp only [Nat.cast_add, Nat.cast_one, pow_add, pow_one, mul_neg_one, map_neg]
    ring

lemma q101 (M : ℕ) (hM : Odd M) :
    q13 M = C (1/2) * (1+q18 (2*M)) * q52 := by
  have h := q76 M
  rw [hM.neg_one_pow] at h
  simp only [map_neg, map_one, neg_one_mul, sub_neg_eq_add] at h
  calc
    q13 M = (q65*q52) * q13 M := by rw [q100]; simp
    _ = C (1/2) * ((q18 1+q18 (-1))*q13 M) * q52 := by unfold q65; ring
    _ = _ := by rw [h]

lemma q87 (M n : ℕ) :
    q6 n (q13 M) = ∑ j ∈ range M, (-1:ℚ)^j * (2*j+1)^n := by
  simp only [q13, q6, map_sum, mul_sum, coeff_C_mul, q18, coeff_rescale,
    coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
  apply sum_congr rfl
  intro j hj
  field_simp

lemma q73 (n : ℕ) (x : ℚ) :
    q6 (2*n) (q18 x * q52) = ∑ l ∈ range (n+1),
      ((2*n).choose (2*l) : ℚ) * x^(2*l) * (q0 (n-l) : ℚ) := by
  rw [mul_comm (q18 x) q52, q97, sum_range_succ, q31]
  simp only [q24, q37, mul_zero, zero_mul, add_zero]
  have hterm : ∀ k ∈ range n,
      ((2*n).choose (2*k) : ℚ) * (q0 k : ℚ) * q6 (2*n-2*k) (q18 x) =
      ((2*n).choose (2*k) : ℚ) * (q0 k : ℚ) * x^(2*(n-k)) := by
    intro k hk
    rw [show 2*n-2*k=2*(n-k) by omega, q21]
  rw [sum_congr rfl hterm]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, q21, pow_zero,
    mul_one]
  have hsplit : (∑ k ∈ range n, ((2*n).choose (2*k) : ℚ) * (q0 k : ℚ) * x^(2*(n-k))) +
      (q0 n : ℚ) = ∑ k ∈ range (n+1),
        ((2*n).choose (2*k) : ℚ) * (q0 k : ℚ) * x^(2*(n-k)) := by
    rw [sum_range_succ]
    simp
  rw [hsplit, ← sum_range_reflect]
  apply sum_congr rfl
  intro l hl
  have hl' : l≤n := Nat.le_of_lt_succ (mem_range.mp hl)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hl']
  have hc : (2*n).choose (2*(n-l)) = (2*n).choose (2*l) := by
    rw [show 2*(n-l)=2*n-2*l by omega, Nat.choose_symm (by omega)]
  rw [hc]
  ring

lemma q59 (M n : ℕ) (hM : Odd M) :
    (∑ j ∈ range M, (-1:ℚ)^j * (2*j+1)^(2*n)) =
      (q0 n : ℚ) + ∑ l ∈ Icc 1 n,
        ((2*n).choose (2*l) : ℚ) * 2^(2*l-1) * (M:ℚ)^(2*l) *
          (q0 (n-l) : ℚ) := by
  rw [← q87, q101 M hM]
  rw [mul_assoc, q63, add_mul, one_mul, q77,
    q24, q73]
  have hsplit : (∑ l ∈ range (n+1), ((2*n).choose (2*l) : ℚ) *
      (2*M)^(2*l) * (q0 (n-l) : ℚ)) = (q0 n : ℚ) +
      ∑ l ∈ Icc 1 n, ((2*n).choose (2*l) : ℚ) *
        (2*M)^(2*l) * (q0 (n-l) : ℚ) := by
    rw [show range (n+1) = Icc 0 n by ext k; simp,
      ← insert_Icc_add_one_left_eq_Icc (show 0≤n by omega)]
    rw [sum_insert (by simp)]
    simp
  rw [hsplit]
  calc
    _ = (q0 n : ℚ) + ∑ l ∈ Icc 1 n,
      (1/2) * (((2*n).choose (2*l) : ℚ) * (2*M)^(2*l) * (q0 (n-l) : ℚ)) := by
        rw [← mul_sum]; ring
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro l hl
      have hl' : 1≤l := (mem_Icc.mp hl).1
      have hp : (2:ℚ)^(2*l) = 2 * 2^(2*l-1) := by
        rw [← pow_succ', show 2*l-1+1=2*l by omega]
      rw [mul_pow, hp]
      ring

lemma q83 (n : ℕ) : q0 (2*n) = E (2*n) := by
  simp [q0, pow_mul]

lemma q89 (M k : ℕ) (hM : Odd M) :
    q28 M k - E (2*k) = ∑ l ∈ Icc 1 (2*k),
      ((4*k).choose (2*l) : ℤ) * 2^(2*l-1) * (M:ℤ)^(2*l) *
        q0 (2*k-l) := by
  have h := q59 M (2*k) hM
  rw [q83] at h
  have hidx : 2*(2*k)=4*k := by omega
  rw [hidx] at h
  have hi : q28 M k = E (2*k) + ∑ l ∈ Icc 1 (2*k),
      ((4*k).choose (2*l) : ℤ) * 2^(2*l-1) * (M:ℤ)^(2*l) *
        q0 (2*k-l) := by
    unfold q28
    exact_mod_cast h
  linarith

lemma q90 (N k : ℕ) (hk : 1≤k) (hkN : k≤N) :
    (q20 N : ℤ) * k ∣ q28 (q9 N) k - E (2*k) := by
  rw [q89 _ _ (q88 N)]
  change (4*(q9 N : ℤ)*k) ∣ _
  apply Finset.dvd_sum
  intro l hl
  have hld := q106 N l (mem_Icc.mp hl).1 (by have := (mem_Icc.mp hl).2; omega)
  exact dvd_mul_of_dvd_left (q72 _ k l hk (mem_Icc.mp hl).1 hld) _

lemma q95 (N k : ℕ) (hk : 1≤k) (hkN : k≤N) :
    ∃ z : ℤ, ((q28 (q9 N) k : ℚ) - (E (2*k) : ℚ))/(k:ℚ) =
      (q20 N : ℚ) * z := by
  obtain ⟨z, hz⟩ := q90 N k hk hkN
  refine ⟨z, ?_⟩
  have hk0 : (k:ℚ) ≠ 0 := by positivity
  apply (div_eq_iff hk0).mpr
  have hzq : (q28 (q9 N) k : ℚ) - (E (2*k) : ℚ) =
      (q20 N : ℚ) * k * z := by exact_mod_cast hz
  rw [hzq]
  ring

lemma q70 (N k : ℕ) (hk : 1≤k) (hkN : k≤N) :
    ∃ z : ℤ, ((E (2*k) : ℚ) - (q28 (q9 N) k : ℚ))/(k:ℚ) =
      (q20 N : ℚ) * z := by
  obtain ⟨z, hz⟩ := q95 N k hk hkN
  refine ⟨-z, ?_⟩
  rw [Int.cast_neg]
  rw [show (E (2*k) : ℚ) - (q28 (q9 N) k : ℚ) =
      -((q28 (q9 N) k : ℚ) - (E (2*k) : ℚ)) by ring, neg_div, hz]
  ring

end OEISA255912Proof

end

section

open scoped BigOperators
open PowerSeries

namespace OEISA255912Proof

theorem q75 {K : Type*} [CommSemiring K] (R S : PowerSeries K) (n : ℕ) :
    coeff n (R * S) = ∑ i : Fin (n + 1), coeff i.val R * coeff (n - i.val) S := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range]

theorem q78 (R : PowerSeries ℤ) :
    derivative ℚ (PowerSeries.map (Int.castRingHom ℚ) R) =
      PowerSeries.map (Int.castRingHom ℚ) (derivative ℤ R) := by
  ext n
  simp [coeff_derivative]

theorem q69 (D : PowerSeries ℚ) (hD : coeff 0 D = 0) :
    coeff 0 ((exp ℚ).subst D) = 1 := by
  have hD' : constantCoeff D = 0 := by simpa only [coeff_zero_eq_constantCoeff] using hD
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hD'),
    finsum_eq_single _ 0]
  · simp
  · intro j hj
    simp only [coeff_zero_eq_constantCoeff, map_pow, hD', zero_pow hj, smul_zero]

theorem q58 (N : ℕ) (R D : PowerSeries ℚ) (g : ℕ → ℤ)
    (hR0 : coeff 0 R = 1)
    (hR : derivative ℚ R = R * mk (fun n => (g (n + 1) : ℚ)))
    (hD0 : coeff 0 D = 0)
    (hD : ∀ k, 1 ≤ k → k ≤ N →
      coeff k D = ((E (2 * k) : ℚ) - (g k : ℚ)) / (k : ℚ)) :
    ∀ n, n ≤ N → coeff n (R * (exp ℚ).subst D) = a n := by
  let F := R * (exp ℚ).subst D
  let H := mk (fun n => (g (n + 1) : ℚ)) + derivative ℚ D
  have hDsubst : HasSubst D := HasSubst.of_constantCoeff_zero'
    (by simpa only [coeff_zero_eq_constantCoeff] using hD0)
  have hF0 : coeff 0 F = 1 := by
    simp [F, q75, hR0, q69 D hD0]
  have hF : derivative ℚ F = H * F := by
    dsimp [F, H]
    rw [Derivation.leibniz, derivative_subst hDsubst, derivative_exp, hR]
    simp only [smul_eq_mul]
    ring
  have hH (i : ℕ) (hi : i < N) : coeff i H = (E (2 * (i + 1)) : ℚ) := by
    dsimp [H]
    rw [map_add, coeff_mk, coeff_derivative, hD (i + 1) (by omega) (by omega)]
    push_cast
    field_simp
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero =>
      change coeff 0 F = OMA.S_oeis_a255912.a 0
      rw [OMA.S_oeis_a255912.a]
      exact hF0
    | succ n =>
      change coeff (n + 1) F = OMA.S_oeis_a255912.a (n + 1)
      rw [OMA.S_oeis_a255912.a]
      change coeff (n + 1) F =
        (∑ k : Fin (n + 1), (E (2 * (k.val + 1)) : ℚ) * a (n - k.val)) /
          ((n : ℚ) + 1)
      apply (eq_div_iff (by positivity : (n : ℚ) + 1 ≠ 0)).mpr
      have hc := congrArg (coeff n) hF
      rw [coeff_derivative, q75 H F n] at hc
      calc
        coeff (n + 1) F * ((n : ℚ) + 1) =
            ∑ i : Fin (n + 1), coeff i.val H * coeff (n - i.val) F := hc
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hH i.val (by omega), ih (n - i.val) (by omega) (by omega)]

end OEISA255912Proof

end

section

open scoped BigOperators
open PowerSeries

namespace OEISA255912Proof

noncomputable def q16 {R : Type*} [Semiring R] (r : R) : PowerSeries R :=
  PowerSeries.mk fun n => r ^ n

noncomputable def lin {R : Type*} [Ring R] (r : R) : PowerSeries R :=
  1 - PowerSeries.C r * PowerSeries.X

@[simp] theorem q98 {R : Type*} [Semiring R] (r : R) (n : ℕ) :
    PowerSeries.coeff n (q16 r) = r ^ n := by simp [q16]

@[simp] theorem q104 {R : Type*} [Semiring R] (r : R) :
    PowerSeries.constantCoeff (q16 r) = 1 := by simp [q16]

@[simp] theorem q105 {R : Type*} [Ring R] (r : R) :
    PowerSeries.constantCoeff (lin r) = 1 := by simp [lin]

theorem q41 {R : Type*} [CommRing R] (r : R) :
    q16 r * lin r = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
      rw [lin, mul_sub, mul_one]
      simp only [map_sub]
      rw [show q16 r * (C r * X) = (C r * q16 r) * X by ring]
      simp [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul, pow_succ, mul_comm]

theorem q40 {R : Type*} [CommRing R] (r : R) :
    lin r * q16 r = 1 := by rw [mul_comm, q41]

theorem q93 {R : Type*} [CommRing R] (r : R) :
    PowerSeries.derivative R (q16 r) = C r * q16 r ^ 2 := by
  have h := congrArg (PowerSeries.derivative R) (q41 r)
  simp only [Derivation.leibniz, lin, map_sub, PowerSeries.derivative_one,
    PowerSeries.derivative_C, PowerSeries.derivative_X, zero_smul, smul_eq_mul,
    mul_one, add_zero, zero_sub] at h
  have h' : PowerSeries.derivative R (q16 r) * lin r = C r * q16 r := by
    dsimp [lin]
    linear_combination h
  calc
    PowerSeries.derivative R (q16 r) =
        (PowerSeries.derivative R (q16 r) * lin r) * q16 r := by
          rw [mul_assoc, q40, mul_one]
    _ = C r * q16 r ^ 2 := by rw [h']; ring

theorem q109 {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (r : R) :
    PowerSeries.map f (q16 r) = q16 (f r) := by
  ext n
  simp [q16]

theorem q110 {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (r : R) :
    PowerSeries.map f (lin r) = lin (f r) := by simp [lin]

def q25 (j : ℕ) : ℤ := ((2*j+1 : ℕ) : ℤ)^4

noncomputable def q62 (j : ℕ) : PowerSeries ℤ :=
  if Even j then q36 j else q61 j

theorem q19 (j : ℕ) : q36 j = q16 (q25 j) := rfl
theorem q34 (j : ℕ) : q61 j = lin (q25 j) := rfl

@[simp] theorem q44 (M : ℕ) :
    PowerSeries.coeff 0 (q1 M) = 1 := by
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, q1, map_prod]
  apply Finset.prod_eq_one
  intro j hj
  split_ifs <;> simp [q19, q34]

theorem q80 (j : ℕ) :
    PowerSeries.derivative ℤ (q62 j) =
      (C ((-1 : ℤ)^j * q25 j) * q16 (q25 j)) * q62 j := by
  by_cases hj : Even j
  · have hs : (-1 : ℤ)^j = 1 := hj.neg_one_pow
    simp only [q62, if_pos hj, q19, hs, one_mul]
    rw [q93]
    ring
  · have hs : (-1 : ℤ)^j = -1 := (Nat.not_even_iff_odd.mp hj).neg_one_pow
    simp only [q62, if_neg hj, q34, hs, neg_one_mul, map_neg]
    rw [mul_assoc, q41, mul_one]
    simp [lin, Derivation.leibniz, smul_eq_mul]

noncomputable def q14 (M : ℕ) : PowerSeries ℤ :=
  ∑ j ∈ Finset.range M, C ((-1 : ℤ)^j * q25 j) * q16 (q25 j)

theorem q48 (M n : ℕ) :
    PowerSeries.coeff n (q14 M) = q28 M (n+1) := by
  simp only [q14, map_sum, PowerSeries.coeff_C_mul, q98, q28]
  apply Finset.sum_congr rfl
  intro j hj
  rw [q25, mul_assoc, ← pow_succ', ← pow_mul]

theorem q15 (M : ℕ) :
    PowerSeries.derivative ℤ (q1 M) =
      q14 M * q1 M := by
  induction M with
  | zero => simp [q1, q14, PowerSeries.derivative_one]
  | succ M ih =>
      have hR : q1 (M+1) = q1 M * q62 M := by
        simp [q1, q62, Finset.prod_range_succ]
      have hG : q14 (M+1) = q14 M +
          C ((-1 : ℤ)^M * q25 M) * q16 (q25 M) := by
        simp [q14, Finset.sum_range_succ]
      rw [hR, hG, Derivation.leibniz, ih, q80]
      simp only [smul_eq_mul]
      ring

theorem q79 (M n : ℕ) :
    (n+1 : ℤ) * PowerSeries.coeff (n+1) (q1 M) =
      ∑ k : Fin (n+1), q28 M (k+1) * PowerSeries.coeff (n-k) (q1 M) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    q28 M (k+1) * PowerSeries.coeff (n-k) (q1 M)) (n+1)]
  have h := congrArg (PowerSeries.coeff n) (q15 M)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [q48, Nat.succ_eq_add_one,
    mul_comm] using h

theorem q43 (M : ℕ) :
    PowerSeries.derivative ℤ (q1 M) =
      q1 M * PowerSeries.mk (fun n => q28 M (n+1)) := by
  rw [q15, mul_comm]
  congr 1
  ext n
  simp [q48]

end OEISA255912Proof

end

section

open scoped BigOperators
open PowerSeries

namespace OEISA255912Proof

def q3 (j : ℕ) : ZMod 100 := ((2*j+1 : ℕ) : ZMod 100)^4

noncomputable def q8 (j : ℕ) : PowerSeries (ZMod 100) :=
  if Even j then q16 (q3 j) else lin (q3 j)

noncomputable def q5 (M : ℕ) : PowerSeries (ZMod 100) :=
  ∏ j ∈ Finset.range M, q8 j

theorem q99 (j : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod 100)) (q62 j) = q8 j := by
  by_cases h : Even j <;>
    simp [q62, q8, h, q19, q34, q109, q110,
      q25, q3]

theorem q60 (M : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod 100)) (q1 M) = q5 M := by
  change PowerSeries.map (Int.castRingHom (ZMod 100))
    (∏ j ∈ Finset.range M, q62 j) = _
  simp [q5, q99]

theorem q26 (j : ℕ) : q3 (j+25) = q3 j := by
  simp only [q3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring_nf
  rw [show (6765201 : ZMod 100) = 1 by decide,
    show (1061208 : ZMod 100) = 8 by decide,
    show (62424 : ZMod 100) = 24 by decide,
    show (1632 : ZMod 100) = 32 by decide]

theorem q91 (j : ℕ) : q8 (j+50) = q8 j := by
  have hb : q3 (j+50) = q3 j := by
    rw [show j+50=(j+25)+25 by omega, q26, q26]
  simp [q8, hb, Nat.even_add, show Even 50 by decide]

theorem q96 (j : ℕ) : q8 j * q8 (j+25) = 1 := by
  have hp : Even (j+25) ↔ ¬ Even j := by
    simp [Nat.even_add, show ¬ Even 25 by decide]
  by_cases h : Even j
  · simp [q8, hp, h, q26, q41]
  · simp [q8, hp, h, q26, q40]

theorem q84 : q5 50 = 1 := by
  change (∏ j ∈ Finset.range (25+25), q8 j) = 1
  rw [Finset.prod_range_add, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j hj
  simpa [Nat.add_comm] using q96 j

theorem q17 (q m : ℕ) :
    q5 (50*q+m) = q5 (50*q) * q5 m := by
  rw [q5, Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hp : Function.Periodic q8 50 := q91
  simpa [Nat.add_comm, Nat.mul_comm] using (hp.nat_mul q) j

theorem q68 (q : ℕ) : q5 (50*q) = 1 := by
  induction q with
  | zero => simp [q5]
  | succ q ih =>
      rw [show 50*(q+1)=50*q+50 by omega, q17, ih,
        q84, one_mul]

theorem q67 (M : ℕ) (hodd : Odd M) (h25 : 25 ∣ M) :
    q5 M = q5 25 := by
  obtain ⟨m,rfl⟩ := h25
  have hm : Odd m := (Nat.odd_mul.mp hodd).2
  obtain ⟨q,hq⟩ := hm
  have he : 25*m=50*q+25 := by omega
  rw [he, q17, q68, one_mul]

noncomputable def q23 (j : ℕ) : Polynomial (ZMod 100) :=
  1 - Polynomial.C (q3 j) * Polynomial.X

noncomputable def q10 (M : ℕ) : Polynomial (ZMod 100) :=
  ∏ j ∈ Finset.range M, if Even j then 1 else q23 j

noncomputable def q4 (M : ℕ) : Polynomial (ZMod 100) :=
  ∏ j ∈ Finset.range M, if Even j then q23 j else 1

theorem q47 (j : ℕ) :
    (q23 j : PowerSeries (ZMod 100)) = lin (q3 j) := by
  simp [q23, lin]

theorem q38 (M : ℕ) :
    PowerSeries.constantCoeff (q4 M : PowerSeries (ZMod 100)) = 1 := by
  induction M with
  | zero => simp [q4]
  | succ M ih =>
      simp only [q4, Finset.prod_range_succ, Polynomial.coe_mul, map_mul]
      change PowerSeries.constantCoeff (q4 M : PowerSeries (ZMod 100)) * _ = 1
      rw [ih]
      by_cases h : Even M <;> simp [h, q47]

theorem q74 (M : ℕ) :
    IsUnit (q4 M : PowerSeries (ZMod 100)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, q38]
  exact isUnit_one

theorem q45 (M : ℕ) :
    (q4 M : PowerSeries (ZMod 100)) * q5 M = q10 M := by
  induction M with
  | zero => simp [q4, q10, q5]
  | succ M ih =>
      have hD : q4 (M+1) = q4 M *
          (if Even M then q23 M else 1) := by
        simp [q4, Finset.prod_range_succ]
      have hN : q10 (M+1) = q10 M *
          (if Even M then 1 else q23 M) := by
        simp [q10, Finset.prod_range_succ]
      have hP : q5 (M+1) = q5 M * q8 M := by
        simp [q5, Finset.prod_range_succ]
      rw [hD, hN, hP, Polynomial.coe_mul, Polynomial.coe_mul]
      by_cases h : Even M
      · simp only [if_pos h, Polynomial.coe_one, q8, if_pos h, q47,
          mul_one]
        calc
          _ = ((q4 M : PowerSeries (ZMod 100)) * q5 M) *
              (lin (q3 M) * q16 (q3 M)) := by ring
          _ = _ := by rw [q40, mul_one, ih]
      · simp only [if_neg h, Polynomial.coe_one, q8, if_neg h, q47,
          mul_one]
        rw [← mul_assoc, ih]

theorem q66
    (certificate : q10 25 * (1 - Polynomial.X) =
      q4 25 * (1 + 4 * Polynomial.X)) :
    q5 25 = (1 + 4 * X) * q16 (1 : ZMod 100) := by
  have hc := congrArg (fun p : Polynomial (ZMod 100) =>
    (p : PowerSeries (ZMod 100))) certificate
  have h4 : ((4 : Polynomial (ZMod 100)) : PowerSeries (ZMod 100)) = 4 :=
    map_ofNat (Polynomial.coeToPowerSeries.ringHom :
      Polynomial (ZMod 100) →+* PowerSeries (ZMod 100)) 4
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X, Polynomial.coe_add, h4] at hc
  have h : q5 25 * (1-X) = (1+4*X) := by
    apply (q74 25).mul_left_cancel
    rw [← mul_assoc, q45]
    exact hc
  calc
    q5 25 = (q5 25 * (1-X)) * q16 (1 : ZMod 100) := by
      rw [mul_assoc]
      have hi : (1-X : PowerSeries (ZMod 100)) * q16 1 = 1 := by
        simpa [lin] using q40 (1 : ZMod 100)
      rw [hi, mul_one]
    _ = _ := by rw [h]

theorem q12
    (certificate : q10 25 * (1 - Polynomial.X) =
      q4 25 * (1 + 4 * Polynomial.X))
    (M n : ℕ) (hodd : Odd M) (h25 : 25 ∣ M)
    (hn : 0 < n) : PowerSeries.coeff n (q1 M) % 100 = 5 := by
  have hs := q60 M
  rw [q67 M hodd h25, q66 certificate] at hs
  have hc := congrArg (PowerSeries.coeff n) hs
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have he : ((1+4*X) * q16 (1 : ZMod 100) : PowerSeries (ZMod 100)) =
      q16 1 + q16 1 * X + q16 1 * X + q16 1 * X + q16 1 * X := by
    ring
  rw [he] at hc
  simp [PowerSeries.coeff_map, q98, PowerSeries.coeff_succ_mul_X] at hc
  exact (ZMod.intCast_eq_intCast_iff' _ 5 100).mp hc

end OEISA255912Proof

end

section

open scoped BigOperators
open Finset Polynomial

namespace OEISA255912Proof

theorem q35 {R : Type*} [CommMonoid R] (L : ZMod 100 → R) :
    (∏ j ∈ range 25, if Even j then 1 else L (q3 j)) =
        (L 1 ^ 2 * L 21 ^ 2 * L 25 ^ 2 * L 81 ^ 2) * L 41 ^ 4 ∧
    (∏ j ∈ range 25, if Even j then L (q3 j) else 1) =
        (L 1 ^ 2 * L 21 ^ 2 * L 25 ^ 2 * L 81 ^ 2) * (L 25 * L 61 ^ 4) := by
  have hb0 : q3 0 = 1 := by decide
  have he0 : Even (0 : ℕ) := by decide
  have hb1 : q3 1 = 81 := by decide
  have he1 : ¬ Even (1 : ℕ) := by decide
  have hb2 : q3 2 = 25 := by decide
  have he2 : Even (2 : ℕ) := by decide
  have hb3 : q3 3 = 1 := by decide
  have he3 : ¬ Even (3 : ℕ) := by decide
  have hb4 : q3 4 = 61 := by decide
  have he4 : Even (4 : ℕ) := by decide
  have hb5 : q3 5 = 41 := by decide
  have he5 : ¬ Even (5 : ℕ) := by decide
  have hb6 : q3 6 = 61 := by decide
  have he6 : Even (6 : ℕ) := by decide
  have hb7 : q3 7 = 25 := by decide
  have he7 : ¬ Even (7 : ℕ) := by decide
  have hb8 : q3 8 = 21 := by decide
  have he8 : Even (8 : ℕ) := by decide
  have hb9 : q3 9 = 21 := by decide
  have he9 : ¬ Even (9 : ℕ) := by decide
  have hb10 : q3 10 = 81 := by decide
  have he10 : Even (10 : ℕ) := by decide
  have hb11 : q3 11 = 41 := by decide
  have he11 : ¬ Even (11 : ℕ) := by decide
  have hb12 : q3 12 = 25 := by decide
  have he12 : Even (12 : ℕ) := by decide
  have hb13 : q3 13 = 41 := by decide
  have he13 : ¬ Even (13 : ℕ) := by decide
  have hb14 : q3 14 = 81 := by decide
  have he14 : Even (14 : ℕ) := by decide
  have hb15 : q3 15 = 21 := by decide
  have he15 : ¬ Even (15 : ℕ) := by decide
  have hb16 : q3 16 = 21 := by decide
  have he16 : Even (16 : ℕ) := by decide
  have hb17 : q3 17 = 25 := by decide
  have he17 : ¬ Even (17 : ℕ) := by decide
  have hb18 : q3 18 = 61 := by decide
  have he18 : Even (18 : ℕ) := by decide
  have hb19 : q3 19 = 41 := by decide
  have he19 : ¬ Even (19 : ℕ) := by decide
  have hb20 : q3 20 = 61 := by decide
  have he20 : Even (20 : ℕ) := by decide
  have hb21 : q3 21 = 1 := by decide
  have he21 : ¬ Even (21 : ℕ) := by decide
  have hb22 : q3 22 = 25 := by decide
  have he22 : Even (22 : ℕ) := by decide
  have hb23 : q3 23 = 81 := by decide
  have he23 : ¬ Even (23 : ℕ) := by decide
  have hb24 : q3 24 = 1 := by decide
  have he24 : Even (24 : ℕ) := by decide
  constructor <;>
    simp only [prod_range_succ, prod_range_zero, hb0, he0, hb1, he1, hb2, he2, hb3, he3, hb4, he4, hb5, he5, hb6, he6, hb7, he7, hb8, he8, hb9, he9, hb10, he10, hb11, he11, hb12, he12, hb13, he13, hb14, he14, hb15, he15, hb16, he16, hb17, he17, hb18, he18, hb19, he19, hb20, he20, hb21, he21, hb22, he22, hb23, he23, hb24, he24,
      ↓reduceIte, mul_one, one_mul, pow_succ, pow_zero] <;> ac_rfl

theorem q32 {R : Type*} [CommRing R]
    (x : R) (h100 : (100:R)=0) :
    (1-41*x)^4*(1-x) = (1-25*x)*(1-61*x)^4*(1+4*x) := by
  linear_combination
    (13845841*x^6 + 1971445*x^5 - 275782*x^4 + 10666*x^3 - 171*x^2 + x) * h100

theorem q29 :
    q10 25 * (1-Polynomial.X) =
      q4 25 * (1+4*Polynomial.X) := by
  let L : ZMod 100 → Polynomial (ZMod 100) := fun r => 1-Polynomial.C r*Polynomial.X
  have hgroup := q35 L
  have hn : q10 25 =
      (L 1^2*L 21^2*L 25^2*L 81^2)*L 41^4 := by
    exact hgroup.1
  have hd : q4 25 =
      (L 1^2*L 21^2*L 25^2*L 81^2)*(L 25*L 61^4) := by
    exact hgroup.2
  have h100 : (100 : Polynomial (ZMod 100))=0 := by
    have h := congrArg (Polynomial.C : ZMod 100 → Polynomial (ZMod 100))
      (show (100:ZMod 100)=0 by decide)
    simpa only [map_ofNat, map_zero] using h
  have hs : L 41^4*(1-Polynomial.X) = (L 25*L 61^4)*(1+4*Polynomial.X) := by
    simpa only [L, map_ofNat] using q32 (Polynomial.X : Polynomial (ZMod 100)) h100
  rw [hn, hd, mul_assoc, hs, mul_assoc]
  ac_rfl

theorem q33 (M n : ℕ) (hodd : Odd M) (h25 : 25 ∣ M)
    (hn : 0<n) : PowerSeries.coeff n (q1 M) % 100 = 5 :=
  q12 q29 M n hodd h25 hn

end OEISA255912Proof

end

section

open scoped BigOperators
open PowerSeries

namespace OEISA255912Proof

noncomputable def q39 (N k : ℕ) : ℤ :=
  if h : 1 ≤ k ∧ k ≤ N then Classical.choose (q70 N k h.1 h.2) else 0

noncomputable def q11 (N : ℕ) : PowerSeries ℤ :=
  mk (q39 N)

theorem q42 (N : ℕ) : coeff 0 (q11 N) = 0 := by
  simp [q11, q39]

theorem q71 (N k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    coeff k (q2 (q20 N) (q11 N)) =
      ((E (2*k) : ℚ) - (q28 (q9 N) k : ℚ))/(k : ℚ) := by
  rw [q2, coeff_C_mul, coeff_map]
  change (q20 N : ℚ) * ((coeff k (q11 N) : ℤ) : ℚ) = _
  rw [q11, coeff_mk, q39, dif_pos ⟨hk, hkN⟩]
  exact (Classical.choose_spec (q70 N k hk hkN)).symm

theorem q22 (M : ℕ) :
    derivative ℚ (PowerSeries.map (Int.castRingHom ℚ) (q1 M)) =
      PowerSeries.map (Int.castRingHom ℚ) (q1 M) *
        mk (fun n => (q28 M (n+1) : ℚ)) := by
  rw [q78, q43, map_mul]
  congr 1

theorem q46 (n : ℕ) :
    ∃ m : ℤ, a n = (m : ℚ) ∧
      m % 100 = coeff n (q1 (q9 n)) % 100 := by
  let R := q1 (q9 n)
  let H := q11 n
  have hH : coeff 0 H = 0 := q42 n
  have hD : coeff 0 (q2 (q20 n) H) = 0 := by
    rw [q2, coeff_C_mul, coeff_map]
    change (q20 n : ℚ) * ((coeff 0 H : ℤ) : ℚ) = 0
    rw [hH]
    simp
  have hR : coeff 0 (PowerSeries.map (Int.castRingHom ℚ) R) = 1 := by
    rw [coeff_map]
    simp [R, q44]
  have heq := q58 n
    (PowerSeries.map (Int.castRingHom ℚ) R) (q2 (q20 n) H)
    (q28 (q9 n)) hR (q22 (q9 n)) hD
    (fun k hk hkN => q71 n k hk hkN) n le_rfl
  obtain ⟨z, hz⟩ := q53 n n le_rfl R H hH
  refine ⟨coeff n R + 100*z, ?_, ?_⟩
  · rw [← heq, hz]
    push_cast
    rfl
  · simp [Int.add_emod, R]

theorem q57 :
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, a n = (m : ℚ) ∧ m % 100 = 5 := by
  intro n hn
  obtain ⟨m, hm, hmod⟩ := q46 n
  refine ⟨m, hm, hmod.trans ?_⟩
  exact q33 (q9 n) n (q88 n)
    (by simp [q9]) (by omega)

end OEISA255912Proof

end

theorem OMA.solution : type_of% @OMA.S_oeis_a255912.main := by
  exact OEISA255912Proof.q57
