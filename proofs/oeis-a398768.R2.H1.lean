import OMAReductions.R_oeis_a398768_R2

/-!
# An obstruction to repeated odd decimal blocks

Let Q be ten to the block length, X the value of the block, and B its
digit product. The value K after m repetitions satisfies
(Q - 1) K = X (Q^m - 1). At 3, lifting the exponent cancels exactly the
valuations of m and Q - 1. At 5 and 7, Q^m - 1 is a unit modulo the prime,
since the total word length is odd. Consequently B^m divides X if B^m m
divides K. The inequalities X < 10^length and B ≥ 3^length rule this out.
-/

namespace A398768Repeated

private theorem product_bounds (w : List ℕ)
    (digits : ∀ d ∈ w, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9) :
    3 ^ w.length ≤ w.prod ∧ w.prod ∣ 315 ^ w.length := by
  induction w with
  | nil => simp
  | cons d w ih =>
    obtain ⟨lo, dv⟩ := ih (fun t ht => digits _ (List.mem_cons_of_mem _ ht))
    have hd := digits d (by simp)
    have hdlo : 3 ≤ d := by omega
    have hddv : d ∣ 315 := by rcases hd with rfl | rfl | rfl | rfl <;> decide
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact ⟨Nat.mul_le_mul hdlo lo, Nat.mul_dvd_mul hddv dv⟩

private theorem mod_seven (n : ℕ) (ho : Odd n) :
    10 ^ n % 7 = 3 ∨ 10 ^ n % 7 = 5 ∨ 10 ^ n % 7 = 6 := by
  obtain ⟨t, rfl⟩ := ho
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, pow_add, Nat.mul_mod]
    rcases ih with h | h | h <;> rw [h] <;> decide

private theorem repetition_identity (w : List ℕ) (m : ℕ) :
    (10 ^ w.length - 1) * Nat.ofDigits 10 (List.replicate m w).flatten =
      Nat.ofDigits 10 w * ((10 ^ w.length) ^ m - 1) := by
  let q := 10 ^ w.length
  have hq : 1 ≤ q := Nat.one_le_pow _ _ (by decide)
  have hqm (i : ℕ) : 1 ≤ q ^ i := Nat.one_le_pow _ _ hq
  change (q - 1) * _ = _ * (q ^ m - 1)
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, Nat.ofDigits_append]
    change (q - 1) * (Nat.ofDigits 10 w + q * _) = _
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (q - 1) q, Nat.mul_assoc, ih, pow_succ]
    have e : (q - 1) + q * (q ^ m - 1) = q ^ m * q - 1 := by
      have e₁ := Nat.sub_add_cancel hq
      have e₂ := Nat.sub_add_cancel (hqm m)
      have e₃ := Nat.sub_add_cancel (Nat.mul_pos (by omega : 0 < q ^ m) (by omega : 0 < q))
      nlinarith only [e₁, congrArg (q * ·) e₂, e₃]
    rw [← e]
    ring

private theorem block_product_divides (w : List ℕ) (m : ℕ)
    (digits : ∀ d ∈ w, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9)
    (hl : Odd w.length) (hm : Odd m) (hX : 0 < Nat.ofDigits 10 w)
    (hd : w.prod ^ m * m ∣ Nat.ofDigits 10 (List.replicate m w).flatten) :
    w.prod ^ m ∣ Nat.ofDigits 10 w := by
  let q := 10 ^ w.length
  have hL : 0 < w.length := by obtain ⟨z, hz⟩ := hl; omega
  have hM : 0 < m := by obtain ⟨z, hz⟩ := hm; omega
  have hQ : 1 < q := one_lt_pow₀ (by decide) hL.ne'
  have hN : 1 < q ^ m := one_lt_pow₀ hQ hM.ne'
  obtain ⟨lo, dv⟩ := product_bounds w digits
  have hpow : 0 < 3 ^ w.length := by positivity
  have hB : w.prod ^ m ≠ 0 := pow_ne_zero _ (by omega)
  have e : (w.prod ^ m * m) * (q - 1) ∣ Nat.ofDigits 10 w * (q ^ m - 1) := by
    rw [← repetition_identity, Nat.mul_comm (q - 1)]
    exact Nat.mul_dvd_mul hd dvd_rfl
  have ve := (Nat.factorization_le_iff_dvd
    (mul_ne_zero (mul_ne_zero hB hM.ne') (by omega)) (mul_ne_zero hX.ne' (by omega))).mpr e
  apply (Nat.factorization_prime_le_iff_dvd hB hX.ne').mp
  intro p hp
  by_cases hpB : p ∣ w.prod ^ m
  · have hp315 := hp.dvd_of_dvd_pow ((hp.dvd_of_dvd_pow hpB).trans dv)
    have hf := ve p
    simp only [Nat.factorization_mul (mul_ne_zero hB hM.ne') (by omega : q - 1 ≠ 0),
      Nat.factorization_mul hB hM.ne', Nat.factorization_mul hX.ne' (by omega : q ^ m - 1 ≠ 0),
      Finsupp.add_apply] at hf
    rw [show 315 = 3 * 3 * 5 * 7 by decide] at hp315
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7), or_self] at hp315
    rcases hp315 with (rfl | rfl) | rfl
    · have modq : q % 3 = 1 := by
        simpa [q, Nat.ModEq] using (show Nat.ModEq 3 10 1 by decide).pow w.length
      have lte := padicValNat.pow_sub_pow (p := 3) (x := q) (y := 1) (by decide)
        hQ (by omega) (by omega) hM.ne'
      simp only [one_pow] at lte
      simp only [Nat.factorization_def _ (by decide : Nat.Prime 3)] at hf ⊢
      omega
    · have modq : q ^ m % 5 = 0 := by
        have t : 0 < w.length * m := Nat.mul_pos hL hM
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
        rw [← pow_mul, hj, pow_succ, Nat.mul_mod]
        simp
      have vzero := Nat.factorization_eq_zero_of_not_dvd (show ¬ 5 ∣ q ^ m - 1 by omega)
      omega
    · have modq := mod_seven (w.length * m) (hl.mul hm)
      rw [pow_mul] at modq
      change q ^ m % 7 = 3 ∨ q ^ m % 7 = 5 ∨ q ^ m % 7 = 6 at modq
      have vzero := Nat.factorization_eq_zero_of_not_dvd (show ¬ 7 ∣ q ^ m - 1 by omega)
      omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hpB]; exact Nat.zero_le _

theorem repeated_block_impossible (w : List ℕ) (m : ℕ)
    (digits : ∀ d ∈ w, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9)
    (hl : Odd w.length) (hm : Odd m) (hm2 : 2 ≤ m) :
    ¬ w.prod ^ m * m ∣ Nat.ofDigits 10 (List.replicate m w).flatten := by
  have hlpos : 0 < w.length := by obtain ⟨t, ht⟩ := hl; omega
  have hm3 : 3 ≤ m := by obtain ⟨t, ht⟩ := hm; omega
  have hX : 0 < Nat.ofDigits 10 w := by
    cases w with
    | nil => simp at hlpos
    | cons d w =>
      have := digits d (by simp)
      change 0 < d + 10 * Nat.ofDigits 10 w
      omega
  intro hd
  have ub := Nat.le_of_dvd hX (block_product_divides w m digits hl hm hX hd)
  have h₁ := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide)
    (fun d (h : d ∈ w) => show d < 10 by have := digits d h; omega)
  have h₂ : 10 ^ w.length < (3 ^ m) ^ w.length := by
    apply Nat.pow_lt_pow_left _ hlpos.ne'
    have h : 3 ^ 3 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm3
    omega
  have h₃ := Nat.pow_le_pow_left (product_bounds w digits).1 m
  rw [← pow_mul, Nat.mul_comm m, pow_mul] at h₂
  omega

end A398768Repeated

theorem OMA.solution : OMA.R_oeis_a398768_R2.H1 :=
  A398768Repeated.repeated_block_impossible
