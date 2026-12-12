import OMAReductions.R_OeisA212496_conjecture_6_R1
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

-- Credit: @realleinzi

/-!
At an odd prime the new summand is positive. Truncate beyond any given index
at such a prime and minimize the gap above Sun's lower bound. The gap follows
the sign of each summand, so its minimum occurs at a negative-to-positive
transition. At both parities the value at the transition is determined by
the same two ordinary weighted Liouville sums at indices m and 2m.
-/

namespace OMA.R_OeisA212496_conjecture_6_R1_H2_R2

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

private theorem weighted_identity (n : ℕ) :
    let W (t : ℕ) : ℚ := ∑ j ∈ Finset.Icc 1 t, (liouville j : ℚ) / (j : ℚ)
    OeisA212496.b n = -W n - W (n/2) := by
  let term (k : ℕ) : ℚ := (liouville k : ℚ) / (k : ℚ)
  let weighted (t : ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 t, term k
  change OeisA212496.b n = -weighted n - weighted (n/2)
  have weighted_succ (n : ℕ) : weighted (n+1) = weighted n + term (n+1) :=
    Finset.sum_Icc_succ_top (by omega) _

  have term_double (k : ℕ) : term (2*k) = -(term k)/2 := by
    have two : liouville 2 = -1 := by decide +kernel
    simp [term, liouville_apply_mul, two, div_eq_mul_inv]
    ring

  have alternating_succ (n : ℕ) : OeisA212496.b (n+1) = OeisA212496.b n +
      (if (n+1)%2 = 0 then term (n+1) else -(term (n+1))) := by
    unfold OeisA212496.b
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    congr 1
    simp only [term, liouville_apply (Nat.succ_ne_zero n), neg_one_pow_eq_ite, Nat.even_iff]
    rw [Nat.add_mod (n + 1) (Ω (n + 1))]
    simp only [Nat.succ_eq_add_one]
    have hn := Nat.mod_lt (n + 1) (by decide : 0 < 2)
    have ho := Nat.mod_lt (Ω (n + 1)) (by decide : 0 < 2)
    rcases (by omega : (n + 1) % 2 = 0 ∨ (n + 1) % 2 = 1) with h | h <;>
      rcases (by omega : Ω (n + 1) % 2 = 0 ∨ Ω (n + 1) % 2 = 1) with j | j <;>
        simp [h, j, div_eq_mul_inv]

  induction n with
  | zero => simp [OeisA212496.b, weighted]
  | succ n ih =>
    rw [alternating_succ, ih, weighted_succ]
    by_cases even : (n+1)%2 = 0
    · rw [if_pos even, show (n+1)/2 = n/2+1 by omega, weighted_succ]
      have doubled : term (n+1) = -(term (n/2+1))/2 := by
        conv_lhs => rw [show n+1 = 2*(n/2+1) by omega]
        exact term_double _
      rw [doubled]
      ring
    · rw [if_neg even, show (n+1)/2 = n/2 by omega]
      ring

private theorem exp_three : Real.exp 3 < 1000000 := by
  calc
    Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    _ < (3 : ℝ) ^ 3 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)
    _ < _ := by norm_num

private theorem envelope_anti {x y : ℝ} (hx : 1000000 ≤ x) (hxy : x ≤ y) :
    Real.log (Real.log y) / Real.sqrt y ≤ Real.log (Real.log x) / Real.sqrt x := by
  have hxpos : 0 < x := by linarith
  have hlx : 3 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).2 (exp_three.le.trans hx)
  have hlogs := Real.log_le_log hxpos hxy
  have hly : 0 < Real.log y := by linarith
  have hsmall : Real.exp 1 ≤ Real.log x := Real.exp_one_lt_three.le.trans hlx
  have hen : Real.exp 2 ≤ x := (Real.exp_le_exp.mpr (by norm_num : (2:ℝ) ≤ 3)).trans (exp_three.le.trans hx)
  have h₁ := Real.log_div_self_antitoneOn hsmall (hsmall.trans hlogs) hlogs
  have h₂ := Real.log_div_sqrt_antitoneOn hen (hen.trans hxy) hxy
  calc
    Real.log (Real.log y) / Real.sqrt y =
        (Real.log (Real.log y) / Real.log y) * (Real.log y / Real.sqrt y) := by
          field_simp [hly.ne']
    _ ≤ (Real.log (Real.log x) / Real.log x) * (Real.log x / Real.sqrt x) :=
      mul_le_mul h₁ h₂ (div_nonneg hly.le (Real.sqrt_nonneg _))
        (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))
    _ = _ := by field_simp [show Real.log x ≠ 0 by linarith]

private theorem envelope_drop {x : ℝ} (hx : 1000000 ≤ x) :
    Real.log (Real.log x) / Real.sqrt x - Real.log (Real.log (x+1)) / Real.sqrt (x+1) <
      1 / (x+1) := by
  have xp : 0 < x := by linarith
  have yp : 0 < x + 1 := by linarith
  have lp := Real.log_pos (by linarith : 1 < x)
  let s := Real.sqrt x
  let t := Real.sqrt (x+1)
  have sp : 0 < s := Real.sqrt_pos.2 xp
  have tp : 0 < t := Real.sqrt_pos.2 yp
  have st : s ≤ t := Real.sqrt_le_sqrt (by linarith)
  have slt : s < t := Real.sqrt_lt_sqrt xp.le (by linarith)
  have ss : s ^ 2 = x := Real.sq_sqrt xp.le
  have tt : t ^ 2 = x + 1 := Real.sq_sqrt yp.le
  have ll := Real.log_le_log lp (Real.log_le_log xp (by linarith : x ≤ x+1))
  have log_bound : Real.log (Real.log x) ≤ s := by
    have ls := Real.log_le_sub_one_of_pos sp
    have eqn : Real.log s = Real.log x / 2 := Real.log_sqrt xp.le
    have hl := Real.log_le_log lp (show Real.log x ≤ 2*s by linarith)
    rw [Real.log_mul (by norm_num) sp.ne'] at hl
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  change Real.log (Real.log x) / s - Real.log (Real.log (x+1)) / t < _
  calc
    _ ≤ Real.log (Real.log x) / s - Real.log (Real.log x) / t :=
      sub_le_sub_left (div_le_div_of_nonneg_right ll tp.le) _
    _ = (Real.log (Real.log x) / s) * ((t-s)/t) := by field_simp
    _ ≤ 1 * ((t-s)/t) :=
      mul_le_mul_of_nonneg_right ((div_le_one sp).2 log_bound) (div_nonneg (sub_nonneg.2 st) tp.le)
    _ < 1 / (x+1) := by
      rw [one_mul, ← tt, pow_two, div_lt_div_iff₀ tp (mul_pos tp tp)]
      have hdiff : (t-s)*t < 1 := by nlinarith [mul_pos (sub_pos.2 slt) sp]
      simpa only [mul_assoc, one_mul] using mul_lt_mul_of_pos_right hdiff tp

private theorem real_succ (n : ℕ) :
    (OeisA212496.b (n+1) : ℝ) = (OeisA212496.b n : ℝ) +
      (if (n+1 + Ω (n+1)) % 2 = 0 then 1 else -1) / (n+1 : ℝ) := by
  unfold OeisA212496.b
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]
  push_cast
  split <;> simp

private theorem first_negative : (1000001 + Ω 1000001) % 2 ≠ 0 := by
  have factors : Ω 1000001 = 2 := by
    rw [show (1000001 : ℕ) = 101 * 9901 by decide,
      ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime (by norm_num1),
      ArithmeticFunction.cardFactors_apply_prime (by norm_num1)]
  rw [factors]
  decide

private theorem of_troughs
    (trough : ∀ k : ℕ, 1000000 < k → (k + Ω k) % 2 ≠ 0 →
      (k+1 + Ω (k+1)) % 2 = 0 →
      -Real.log (Real.log (k : ℝ)) / Real.sqrt (k : ℝ) < (OeisA212496.b k : ℝ))
    (n : ℕ) (hn : 1000000 < n) :
    -Real.log (Real.log (n : ℝ)) / Real.sqrt (n : ℝ) < (OeisA212496.b n : ℝ) := by
  let gap (j : ℕ) := (OeisA212496.b j : ℝ) + Real.log (Real.log (j : ℝ)) / Real.sqrt (j : ℝ)
  have up (j : ℕ) (hj : 1000000 ≤ j) (hs : (j+1 + Ω (j+1)) % 2 = 0) :
      gap j < gap (j+1) := by
    have he := envelope_drop (x := (j : ℝ)) (by exact_mod_cast hj)
    dsimp only [gap]
    rw [real_succ, if_pos hs, Nat.cast_add_one]
    linarith
  have down (j : ℕ) (hj : 1000000 ≤ j) (hs : (j+1 + Ω (j+1)) % 2 ≠ 0) :
      gap (j+1) < gap j := by
    have he := envelope_anti (x := (j : ℝ)) (y := (j : ℝ)+1) (by exact_mod_cast hj) (by linarith)
    dsimp only [gap]
    rw [real_succ, if_neg hs, Nat.cast_add_one, neg_div]
    linarith [show 0 < 1 / ((j : ℝ)+1) by positivity]
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (n+1)
  have hpterm : (p + Ω p) % 2 = 0 := by
    rw [ArithmeticFunction.cardFactors_apply_prime hprime]
    obtain ⟨z, hz⟩ := hprime.odd_of_ne_two (by omega)
    omega
  have hnI : n ∈ Finset.Icc 1000001 p := Finset.mem_Icc.mpr (by omega)
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.Icc 1000001 p) gap ⟨n, hnI⟩
  obtain ⟨hklo, hkhi⟩ := Finset.mem_Icc.mp hk
  have hneg : (k + Ω k) % 2 ≠ 0 := by
    intro hplus
    by_cases hkfirst : k = 1000001
    · exact first_negative (hkfirst ▸ hplus)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      exact (up j (by omega) hplus).not_ge
        (hmin j (Finset.mem_Icc.mpr (by omega)))
  have hnext : (k+1 + Ω (k+1)) % 2 = 0 := by
    by_contra hminus
    have hlast : k ≠ p := fun he => hneg (he ▸ hpterm)
    exact (down k (by omega) hminus).not_ge
      (hmin (k+1) (Finset.mem_Icc.mpr (by omega)))
  have hm := hmin n hnI
  have ht := trough k (by omega) hneg hnext
  dsimp only [gap] at hm
  rw [neg_div] at ht ⊢
  linarith

/-- At an even trough the signs are determined by Ω(m) and Ω(2m+1). -/
def H1 : Prop :=
  let W (t : ℕ) : ℚ := ∑ j ∈ Finset.Icc 1 t, (liouville j : ℚ) / (j : ℚ)
  ∀ m : ℕ, 1000000 < 2*m → Ω m % 2 = 0 → Ω (2*m+1) % 2 = 1 →
    ((W (2*m) + W m : ℚ) : ℝ) < Real.log (Real.log (2*m : ℕ)) / Real.sqrt (2*m : ℕ)

/-- At an odd trough the extra negative summand costs exactly 1/(2m+1). -/
def H2 : Prop :=
  let W (t : ℕ) : ℚ := ∑ j ∈ Finset.Icc 1 t, (liouville j : ℚ) / (j : ℚ)
  ∀ m : ℕ, 1000000 < 2*m+1 → Ω (2*m+1) % 2 = 0 → Ω (m+1) % 2 = 1 →
    ((W (2*m) + W m : ℚ) : ℝ) + 1 / ((2*m+1 : ℕ) : ℝ) <
      Real.log (Real.log (2*m+1 : ℕ)) / Real.sqrt (2*m+1 : ℕ)

theorem main : H1 → H2 → OMA.R_OeisA212496_conjecture_6_R1.H2 := by
  intro h₁ h₂ n hn
  let W (t : ℕ) : ℚ := ∑ j ∈ Finset.Icc 1 t, (liouville j : ℚ) / (j : ℚ)
  have even_value (m : ℕ) : (OeisA212496.b (2*m) : ℝ) = -((W (2*m) + W m : ℚ) : ℝ) := by
    have h := weighted_identity (2*m)
    change OeisA212496.b (2*m) = -W (2*m) - W (2*m/2) at h
    rw [show 2*m/2 = m by omega] at h
    exact_mod_cast (show OeisA212496.b (2*m) = -(W (2*m)+W m) by rw [h]; ring)
  refine of_troughs ?_ n hn
  intro k hk hneg hpos
  let m := k/2
  have hm : m ≠ 0 := by dsimp [m]; omega
  have double_omega (j : ℕ) (hj : j ≠ 0) : Ω (2*j) = 1 + Ω j := by
    rw [cardFactors_mul (by decide) hj, cardFactors_apply_prime Nat.prime_two]
  by_cases parity : k % 2 = 0
  · have he : k = 2*m := by dsimp [m]; omega
    rw [he] at hk hneg hpos ⊢
    rw [double_omega m hm] at hneg
    have bound := h₁ m hk (by omega) (by omega)
    change ((W (2*m)+W m : ℚ) : ℝ) < _ at bound
    rw [even_value, neg_div]
    linarith
  · have he : k = 2*m+1 := by dsimp [m]; omega
    rw [he] at hk hneg hpos ⊢
    rw [show 2*m+1+1 = 2*(m+1) by omega, double_omega (m+1) (by omega)] at hpos
    have bound := h₂ m hk (by omega) (by omega)
    change ((W (2*m)+W m : ℚ) : ℝ) + 1 / ((2*m+1 : ℕ) : ℝ) < _ at bound
    rw [real_succ, if_neg hneg, even_value, neg_div, neg_div]
    simp only [Nat.cast_add_one] at bound ⊢
    linarith

end OMA.R_OeisA212496_conjecture_6_R1_H2_R2
