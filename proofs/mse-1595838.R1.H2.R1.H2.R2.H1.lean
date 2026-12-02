import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R2

-- Credit: @thesky1231
/-!
The Euler factors of the totient are grouped into dyadic prime intervals.
Central binomial coefficients control each interval, giving a polynomial in
the logarithm of the larger index. Fibonacci growth then bounds the gap.
-/

open Finset
namespace OMA.FibonacciTotientWindow

private def density (s : Finset ℕ) : ℚ := ∏ p ∈ s, (1 - (p : ℚ)⁻¹)

private theorem density_nonneg (s : Finset ℕ) (hp : ∀ p ∈ s, 1 ≤ p) : 0 ≤ density s := by
  apply prod_nonneg
  intro p h
  have h' : (1 : ℚ) ≤ p := by exact_mod_cast hp p h
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h')

/-- A set of factors with denominators at least d loses at most card/d in density. -/
private theorem density_loss (s : Finset ℕ) (d : ℕ) (hd : 0 < d)
    (hs : ∀ p ∈ s, d ≤ p) : 1 - (s.card : ℚ) / d ≤ density s := by
  induction s using Finset.induction_on with
  | empty => simp [density]
  | @insert a s ha ih =>
    have had := hs a (mem_insert_self _ _)
    have hpos : (0 : ℚ) < d := by exact_mod_cast hd
    have hap : (d : ℚ) ≤ a := by exact_mod_cast had
    have hle : (a : ℚ)⁻¹ ≤ (d : ℚ)⁻¹ := inv_anti₀ hpos hap
    have h1 : (a : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ a by omega))
    have hrec := ih (fun p h => hs p (mem_insert_of_mem h))
    have ha0 : 0 ≤ (a : ℚ)⁻¹ := by positivity
    have hh := mul_le_mul_of_nonneg_left hrec (sub_nonneg.mpr h1)
    rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    simp only [density, prod_insert ha] at hh ⊢
    rw [div_eq_mul_inv] at hh ⊢
    nlinarith [mul_nonneg (mul_nonneg ha0 (Nat.cast_nonneg (α := ℚ) s.card)) (inv_nonneg.mpr hpos.le)]

/-- Each prime in (2^j, 2^(j+1)] divides the central binomial coefficient. -/
private theorem band_card (j : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 ^ j < p ∧ p ≤ 2 ^ j + 2 ^ j) :
    j * s.card ≤ 2 ^ j + 2 ^ j := by
  let c := (2 ^ j + 2 ^ j).choose (2 ^ j)
  have hc : 0 < c := Nat.choose_pos (Nat.le_add_right _ _)
  have hsub : s ⊆ c.primeFactors := by
    intro p hp
    obtain ⟨hp', h1, h2⟩ := hs p hp
    exact Nat.mem_primeFactors.mpr ⟨hp', hp'.dvd_choose_add h1 h1 h2, hc.ne'⟩
  have hu := Nat.le_of_dvd hc ((Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd c))
  have hl : (2 ^ j) ^ s.card ≤ ∏ p ∈ s, p := by
    simpa using (Finset.prod_le_prod' (fun p hp => (hs p hp).2.1.le))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul]
  exact hl.trans (hu.trans (Nat.choose_le_two_pow _ _))


/-- Multiplying dyadic densities telescopes: the j-th band retains at least (j-2)/j. -/
private theorem small_density (k : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ 2 ^ (k+3)) :
    1 ≤ 3 * ((k : ℚ) + 1) * (k + 2) * density s := by
  induction k generalizing s with
  | zero =>
    let t : Finset ℕ := {2, 3, 5, 7}
    have hsub : s ⊆ t := by
      intro p hp
      obtain ⟨hp', hv⟩ := hs p hp
      norm_num at hv
      interval_cases p <;> norm_num [t] at *
    have ht : ∀ p ∈ t, (1 : ℚ) ≤ p := by
      intro p hp
      simp [t] at hp
      rcases hp with h | h | h | h <;> subst p <;> norm_num
    have h := prod_le_prod_of_subset_of_le_one (f := fun p : ℕ => 1 - (p : ℚ)⁻¹)
      hsub (fun p h => sub_nonneg.mpr (inv_le_one_of_one_le₀ (ht p h)))
      (fun p _ _ => sub_le_self _ (by positivity))
    change density t ≤ density s at h
    have htval : density t = 8 / 35 := by norm_num [density, t]
    rw [htval] at h
    push_cast
    linarith
  | succ k ih =>
    let a := s.filter (· ≤ 2 ^ (k+3))
    let b := s.filter (fun p => ¬ p ≤ 2 ^ (k+3))
    have ha := ih a (fun p h => ⟨(hs p (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩)
    have hb' : ∀ p ∈ b, p.Prime ∧ 2 ^ (k+3) < p ∧ p ≤ 2 ^ (k+3) + 2 ^ (k+3) := by
      intro p h
      obtain ⟨hm, hh⟩ := mem_filter.mp h
      obtain ⟨hp, hbound⟩ := hs p hm
      rw [show k+1+3 = (k+3)+1 by omega, pow_succ] at hbound
      exact ⟨hp, by omega, by omega⟩
    have hc := band_card (k+3) b hb'
    have hq : ((k : ℚ) + 3) * b.card ≤ (2 : ℚ) ^ (k+3) + 2 ^ (k+3) := by exact_mod_cast hc
    have he := density_loss b (2 ^ (k+3)) (by positivity) (fun p h => (hb' p h).2.1.le)
    push_cast at he
    have hpos : (0 : ℚ) < 2 ^ (k+3) := by positivity
    have hu : ((k : ℚ) + 3) * (b.card / (2 : ℚ) ^ (k+3)) ≤ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hpos]
      linarith
    have he' := mul_le_mul_of_nonneg_left he (show (0 : ℚ) ≤ k+3 by positivity)
    have hb : (k : ℚ) + 1 ≤ (k+3) * density b := by linarith
    have haa : 0 ≤ density a := density_nonneg _ (fun p h => (hs p (mem_filter.mp h).1).1.one_le)
    have hprod := mul_le_mul_of_nonneg_right hb (show 0 ≤ 3 * ((k : ℚ)+2) * density a by positivity)
    have hsplit : density a * density b = density s := prod_filter_mul_prod_filter_not _ _ _
    rw [← hsplit]
    push_cast
    linarith only [ha,hprod]

private theorem prime_count (x m : ℕ) (hx : 0 < x) (hm : x ≤ 2 ^ m) : x.primeFactors.card ≤ m := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ x.primeFactors.card ≤ ∏ p ∈ x.primeFactors, p := by
      simpa using (Finset.prod_le_prod' (fun p h => (Nat.prime_of_mem_primeFactors h).two_le))
    _ ≤ x := Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x)
    _ ≤ _ := hm

/-- Primes past the cutoff have joint density at least one half. -/
private theorem uniform_totient_bound (x m : ℕ) (hx : 0 < x) (hm : x ≤ 2 ^ m) :
    x ≤ 6 * (Nat.log 2 m + 1) * (Nat.log 2 m + 2) * x.totient := by
  let k := Nat.log 2 m
  let a := x.primeFactors.filter (· ≤ 2 ^ (k+3))
  let b := x.primeFactors.filter (fun p => ¬ p ≤ 2 ^ (k+3))
  have hsmall := small_density k a (fun p h => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1,
    (mem_filter.mp h).2⟩)
  have hbc : b.card ≤ m := (card_filter_le _ _).trans (prime_count x m hx hm)
  have hm2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  change m < 2 ^ (k+1) at hm2
  have hnat : 2 * b.card ≤ 2 ^ (k+3) := by
    rw [show k+3 = (k+1)+2 by omega, pow_add]
    omega
  have hcast : (2 : ℚ) * b.card ≤ (2 : ℚ) ^ (k+3) := by exact_mod_cast hnat
  have he := density_loss b (2 ^ (k+3)) (by positivity) (fun p h => by
    have := (mem_filter.mp h).2; omega)
  push_cast at he
  have hfrac : (b.card : ℚ) / 2 ^ (k+3) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hbig : 1 ≤ 2 * density b := by linarith
  have hmul := mul_le_mul hsmall hbig (by norm_num) (by linarith : 0 ≤ 3 * ((k : ℚ)+1) * (k+2) * density a)
  have hsplit : density a * density b = density x.primeFactors := prod_filter_mul_prod_filter_not _ _ _
  have htot : (x.totient : ℚ) = x * (density a * density b) := by
    rw [hsplit]; exact Nat.totient_eq_mul_prod_factors x
  have hfinal := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℚ) x)
  change x ≤ 6 * (k+1) * (k+2) * x.totient
  exact_mod_cast (show (x : ℚ) ≤ 6 * (k+1) * (k+2) * x.totient by rw [htot]; linarith only [hfinal])


private theorem fib_size : ∀ m : ℕ, Nat.fib m ≤ 2 ^ m
  | 0 => by decide
  | 1 => by decide
  | m+2 => by
    rw [Nat.fib_add_two, pow_succ, pow_succ]
    have h := fib_size (m+1)
    rw [pow_succ] at h
    have h' := fib_size m
    omega

private theorem fib_doubling (n t : ℕ) : 2 ^ t * Nat.fib n ≤ Nat.fib (n + 2 * t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, show n + 2*(t+1) = (n+2*t)+2 by omega, Nat.fib_add_two]
    have hh := Nat.fib_le_fib_succ (n := n+2*t)
    linarith only [ih, hh]

theorem collision_band (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m)
    (heq : (Nat.fib n).totient = (Nat.fib m).totient) :
    2 ^ ((m-n)/2) ≤ 6 * (Nat.log 2 m + 1) * (Nat.log 2 m + 2) := by
  have h := uniform_totient_bound (Nat.fib m) m (Nat.fib_pos.mpr (by omega)) (fib_size m)
  rw [← heq] at h
  have hlow := (fib_doubling n ((m-n)/2)).trans (Nat.fib_mono (show n + 2*((m-n)/2) ≤ m by omega))
  have hupper := h.trans (Nat.mul_le_mul_left _ (Nat.totient_le (Nat.fib n)))
  exact Nat.le_of_mul_le_mul_right (hlow.trans hupper) (Nat.fib_pos.mpr hn)

end OMA.FibonacciTotientWindow

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R1_H2_R2.H1 := by
  intro n m hn hnm heq
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (OMA.FibonacciTotientWindow.collision_band n m hn hnm heq)
  omega
