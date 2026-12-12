import OMAReductions.R_oeis_a384955_R1_H2_R1

-- Step oeis-a384955.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a384955.R1.H2.R1
-- Credit: @para1lel

/-!
Write sₚ for base-p digit sum. Every decimal digit d satisfies
  3d + 7s₅(d) ≤ 28s₂(d) + 6s₃(d).
This is sharp at 4, 8 and 9, and has slack 52 at the mandatory last digit 5.
Summing over the digits and using Kummer's formula allows the coefficients
of v₂ and v₅ to cancel. Since v₅ ≥ v₂ + 1 and v₃ ≤ 1, the decimal digit sum
S would have to satisfy 3S + 68 ≤ 28s₂(S) + 6s₃(S), impossible for S ≥ 25.
-/

namespace DecimalMultinomial
open OMA.S_oeis_a384955

private abbrev ds (p n : ℕ) := (Nat.digits p n).sum

-- Legendre argument adapted from @italianconcerto's reduction and @ajghergich's KummerList.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a1c2f6a2f9e689ab84199dd4914bfe7350d39d03/reductions/oeis-a384955.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a1c2f6a2f9e689ab84199dd4914bfe7350d39d03/proofs/oeis-a384955.R1.H1.R1.H2.lean (via LTS Wiki)
private theorem kummer (p : ℕ) (hp : p.Prime) (m : ℕ) :
    (p-1) * (a m).factorization p + ds p (ds 10 m) =
      ((Nat.digits 10 m).map (ds p)).sum := by
  have leg (n : ℕ) : (p-1) * n.factorial.factorization p + ds p n = n := by
    have := Fact.mk hp
    rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
    exact Nat.sub_add_cancel (Nat.digit_sum_le p n)
  have aux (l : List ℕ) : (l.map Nat.factorial).prod ∣ l.sum.factorial ∧
      (p-1) * (l.map Nat.factorial).prod.factorization p + (l.map (ds p)).sum = l.sum := by
    induction l with
    | nil => simp
    | cons d l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      refine ⟨(Nat.mul_dvd_mul_left _ ih.1).trans (Nat.factorial_mul_factorial_dvd_factorial_add d _), ?_⟩
      rw [Nat.factorization_mul (Nat.factorial_ne_zero d)
        (ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero _) ih.1), Finsupp.add_apply, mul_add]
      have := leg d
      omega
  obtain ⟨hd, hl⟩ := aux (Nat.digits 10 m)
  have h : (ds 10 m).factorial = a m * ((Nat.digits 10 m).map Nat.factorial).prod :=
    (Nat.div_mul_cancel hd).symm
  have ha : a m ≠ 0 := by
    intro he
    rw [he, zero_mul] at h
    exact Nat.factorial_ne_zero _ h
  have hs := leg (ds 10 m)
  rw [h, Nat.factorization_mul ha (ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero _) hd),
    Finsupp.add_apply, mul_add] at hs
  unfold ds at *
  omega

private theorem decimal_bound (m : ℕ) (hm : 0 < m) (h5 : 5 ∣ m) (ho : ¬2 ∣ m) :
    3 * ds 10 m + 7 * ((Nat.digits 10 m).map (ds 5)).sum + 52 ≤
      28 * ((Nat.digits 10 m).map (ds 2)).sum + 6 * ((Nat.digits 10 m).map (ds 3)).sum := by
  have aux (l : List ℕ) (h : ∀ d ∈ l, d < 10) :
      3 * l.sum + 7 * (l.map (ds 5)).sum ≤ 28 * (l.map (ds 2)).sum + 6 * (l.map (ds 3)).sum := by
    induction l with
    | nil => simp
    | cons d l ih =>
      have table : ∀ d : Fin 10, 3*d.val + 7*ds 5 d.val ≤ 28*ds 2 d.val + 6*ds 3 d.val := by
        decide +kernel
      have hd : 3*d + 7*ds 5 d ≤ 28*ds 2 d + 6*ds 3 d := table ⟨d, h d (by simp)⟩
      have hl := ih fun e he => h e (by simp [he])
      simp only [List.map_cons, List.sum_cons]
      omega
  have tail := aux (Nat.digits 10 (m / 10)) fun _ h => Nat.digits_lt_base (by decide) h
  have last : m % 10 = 5 := by omega
  have gap : 3 * 5 + 7 * ds 5 5 + 52 = 28 * ds 2 5 + 6 * ds 3 5 := by decide +kernel
  rw [show ds 10 m = (Nat.digits 10 m).sum from rfl, Nat.digits_def' (by decide : 1 < 10) hm, last]
  simp only [List.map_cons, List.sum_cons]
  omega

-- Retain k low digits and bound the digit sum of the quotient by the quotient itself.
private theorem low (b k n : ℕ) (hb : 1 < b) :
    ds b n ≤ n / b^k + k * (b-1) := by
  induction k generalizing n with
  | zero => simpa using Nat.digit_sum_le b n
  | succ k ih =>
    by_cases hn : n = 0
    · simp [hn, ds]
    have h := ih (n/b)
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at h
    rw [Nat.succ_mul]
    have hl : ds b n = n % b + ds b (n/b) := by
      simp only [ds, Nat.digits_def' hb (Nat.pos_of_ne_zero hn), List.sum_cons]
    have := Nat.mod_lt n (by omega : 0 < b)
    omega

private theorem large_sum (S : ℕ) (h : 25 ≤ S) :
    28 * ds 2 S + 6 * ds 3 S < 3 * S + 68 := by
  by_cases hs : S < 64
  · have table : ∀ n : Fin 64, 25 ≤ n.val →
        28 * ds 2 n.val + 6 * ds 3 n.val < 3 * n.val + 68 := by decide +kernel
    exact table ⟨S,hs⟩ h
  have h₂ := low 2 5 S (by decide)
  have h₃ := low 3 3 S (by decide)
  omega

private theorem no_equality (m : ℕ) (hm : 0 < m) (h5 : 5 ∣ m) (ho : ¬2 ∣ m)
    (hS : 25 ≤ ds 10 m) (h9 : ¬9 ∣ ds 10 m) (he : a m = 10^((a m).factorization 2)*m) : False := by
  have ha : a m ≠ 0 := by rw [he]; positivity
  have v₃ : (a m).factorization 3 ≤ 1 := by
    by_contra! hv
    have h : 9 ∣ a m := (Nat.prime_three.pow_dvd_iff_le_factorization ha).mpr (show 2 ≤ _ from hv)
    rw [he] at h
    have hd := ((by decide : Nat.Coprime 9 10).pow_right _).dvd_of_dvd_mul_left h
    exact h9 (Nat.modEq_zero_iff_dvd.mp ((Nat.modEq_digits_sum 9 10 (by decide) m).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hd)))
  have v₅ : (a m).factorization 2 + 1 ≤ (a m).factorization 5 := by
    have hpos := Nat.Prime.factorization_pos_of_dvd (by norm_num : Nat.Prime 5) hm.ne' h5
    have h10 : (10 : ℕ).factorization 5 = 1 := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
      simp [Nat.prime_two.factorization, (by norm_num : Nat.Prime 5).factorization]
    generalize (a m).factorization 2 = t at he
    rw [he, Nat.factorization_mul (by positivity) hm.ne', Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, h10, smul_eq_mul, mul_one]
    exact Nat.add_le_add_left hpos t
  have h₂ := kummer 2 Nat.prime_two m
  have h₃ := kummer 3 Nat.prime_three m
  have h₅ := kummer 5 (by norm_num) m
  have hd := decimal_bound m hm h5 ho
  have hl := large_sum _ hS
  omega

end DecimalMultinomial

theorem OMA.solution : OMA.R_oeis_a384955_R1_H2_R1.H1 := by
  intro m hm h5 ho hS h9 he
  exact DecimalMultinomial.no_equality m hm h5 ho hS h9 he

