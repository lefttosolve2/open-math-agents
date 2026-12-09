import OMAStatements.S_oeis_a065129

open OMA.S_oeis_a065129

private lemma quotient_irrational {m : ℕ} (hm : ¬ IsSquare m) (k : ℕ) :
    Irrational (completeQuotient m k) := by
  induction k with
  | zero => exact irrational_sqrt_natCast_iff.mpr hm
  | succ k ih => exact (ih.sub_intCast _).inv

private lemma continuant {m : ℕ} (hm : ¬ IsSquare m) (k : ℕ) :
    ∃ A B C D : ℤ, A*D-B*C = (-1)^k ∧
      (A : ℝ) * completeQuotient m k + B =
        Real.sqrt m * ((C : ℝ) * completeQuotient m k + D) := by
  induction k with
  | zero => exact ⟨1, 0, 0, 1, by simp, by simp [completeQuotient]⟩
  | succ k ih =>
    obtain ⟨A, B, C, D, hdet, hfrac⟩ := ih
    let a : ℤ := ⌊completeQuotient m k⌋
    have hz : completeQuotient m k - (a : ℝ) ≠ 0 :=
      ((quotient_irrational hm k).sub_intCast a).ne_zero
    have hinv : (completeQuotient m k - (a : ℝ)) * completeQuotient m (k+1) = 1 :=
      mul_inv_cancel₀ hz
    have hstep : completeQuotient m k * completeQuotient m (k+1) =
        (a : ℝ) * completeQuotient m (k+1) + 1 := by
      linear_combination hinv
    refine ⟨A*a+B, A, C*a+D, C, ?_, ?_⟩
    · rw [pow_succ, ← hdet]
      ring
    · push_cast
      linear_combination completeQuotient m (k+1) * hfrac -
        ((A : ℝ) - Real.sqrt m * (C : ℝ)) * hstep

private lemma pell_of_return {m k : ℕ} (hm : ¬ IsSquare m)
    (hr : returns m k) : ∃ B D : ℤ, B^2 - (m : ℤ)*D^2 = (-1)^k := by
  obtain ⟨A, B, C, D, hdet, hfix⟩ := continuant hm (k+1)
  rw [hr.2] at hfix
  let u := Real.sqrt (m : ℝ)
  let a : ℤ := ⌊u⌋
  let z := (u - (a : ℝ))⁻¹
  have hi : Irrational u := irrational_sqrt_natCast_iff.mpr hm
  have hsq : u^2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  have hw : z * (u - (a : ℝ)) = 1 := inv_mul_cancel₀ (hi.sub_intCast a).ne_zero
  change (A : ℝ)*z+B = u*((C : ℝ)*z+D) at hfix
  have hmul := congrArg (fun v : ℝ => v * (u - (a : ℝ))) hfix
  have hlin : ((B-C+D*a : ℤ) : ℝ) * u = ((B*a+D*(m : ℤ)-A : ℤ) : ℝ) := by
    push_cast
    linear_combination hmul - ((A : ℝ)-u*C) * hw + (D : ℝ)*hsq
  have hcoef : B-C+D*a = 0 := by
    by_contra hne
    have he : u = ((B*a+D*(m : ℤ)-A : ℤ) : ℝ) / ((B-C+D*a : ℤ) : ℝ) :=
      (eq_div_iff (Int.cast_ne_zero.mpr hne)).mpr (by simpa only [mul_comm] using hlin)
    exact (irrational_iff_ne_rational u).mp hi _ _ hne he
  have hconst : B*a+D*(m : ℤ)-A = 0 := by
    rw [hcoef, Int.cast_zero, zero_mul] at hlin
    exact_mod_cast hlin.symm
  have hnorm : B^2-(m : ℤ)*D^2 = -(A*D-B*C) := by
    linear_combination B*hcoef - D*hconst
  refine ⟨B, D, ?_⟩
  rw [hnorm, hdet, pow_succ]
  ring

private lemma period_spec {m : ℕ} (hk : 0 < period m) :
    ¬IsSquare m ∧ returns m (period m) := by
  classical
  by_cases hs : IsSquare m
  · simp [period, hs] at hk
  by_cases hr : ∃ k, returns m k
  · refine ⟨hs, ?_⟩
    simpa only [period, if_neg hs, dif_pos hr] using Nat.find_spec hr
  · simp [period, hs, hr] at hk

private lemma odd_period_prime_divisor {m p : ℕ} (hm : 0 < m)
    (hodd : Odd (period m)) (hp : p.Prime) (hpm : p ∣ m) (hpodd : Odd p) :
    p % 4 = 1 := by
  have hpos : 0 < period m := by have := Nat.odd_iff.mp hodd; omega
  obtain ⟨hns, hret⟩ := period_spec hpos
  obtain ⟨B, D, hPell⟩ := pell_of_return hns hret
  rw [hodd.neg_one_pow] at hPell
  have hcast := congrArg (fun t : ℤ => (t : ZMod m)) hPell
  have hsq : IsSquare (-1 : ZMod m) := by
    refine ⟨(B : ZMod m), ?_⟩
    simpa [ZMod.natCast_self, pow_two] using hcast.symm
  have hpf : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩
  have h3 := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hpf hsq
  have h2 := Nat.odd_iff.mp hpodd
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a065129.main := by
  classical
  constructor
  · intro m hm hdiv
    by_cases he : Even (period m)
    · exact Or.inl he
    have ho := Nat.not_even_iff_odd.mp he
    refine Or.inr ⟨by have := Nat.odd_iff.mp ho; omega, fun p hp hpd => ?_⟩
    have hpodd : Odd p := by
      obtain ⟨j,hj⟩ := hpd
      exact (Nat.odd_mul.mp (hj ▸ ho)).1
    exact odd_period_prime_divisor hm ho hp (hpd.trans hdiv) hpodd
  · intro n _ hodd
    by_cases he : ∃ m, realizes n m
    · have hr : realizes n (entry n) := by
        simpa only [entry, dif_pos he] using Nat.find_spec he
      have hm : 0 < entry n := by have := Nat.odd_iff.mp hodd; omega
      have ho : Odd (period (entry n)) := (Nat.odd_mul.mp (hr.2 ▸ hodd)).1
      refine ⟨hm, fun p hp hpd => ?_⟩
      have hpodd : Odd p := by
        obtain ⟨j,hj⟩ := hpd
        exact (Nat.odd_mul.mp (hj ▸ hodd)).1
      exact odd_period_prime_divisor hm ho hp hpd hpodd
    · simp [entry, he] at hodd
