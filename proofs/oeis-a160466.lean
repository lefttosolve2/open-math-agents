import OMAStatements.S_oeis_a160466

namespace OMA.S_oeis_a160466

private def v (n : ℕ) := n.factorization 2

private lemma v_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    v (a*b) = v a + v b := by
  simp [v, Nat.factorization_mul ha hb]

private lemma v_two : v 2 = 1 := Nat.prime_two.factorization_self

private lemma v_odd (n : ℕ) : v (2*n+1) = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  omega

private lemma central_step (n : ℕ) :
    ((n:ℚ)+1) * (n+1).centralBinom = 2*(2*(n:ℚ)+1)*n.centralBinom := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

private lemma cat_eq (n : ℕ) :
    (catalan n : ℚ) = (n.centralBinom : ℚ)/((n:ℚ)+1) := by
  apply (eq_div_iff (by positivity)).2
  rw [mul_comm]
  exact_mod_cast succ_mul_catalan_eq_centralBinom n

/-- The Catalan summands telescope through successive central binomial coefficients. -/
private lemma partial_eq (k : ℕ) :
    partialCat k = 4 - 8*((k+1).centralBinom : ℚ)/4^(k+1) := by
  induction k with
  | zero => norm_num [partialCat, Nat.centralBinom, Nat.choose]
  | succ k ih =>
    rw [partialCat, Finset.sum_range_succ]
    change partialCat k + (catalan (k+1):ℚ)/4^k = _
    rw [ih, cat_eq, pow_succ (4:ℚ) (k+1), pow_succ (4:ℚ) k]
    have h := central_step (k+1)
    push_cast at h ⊢
    field_simp
    linear_combination 8*h

private lemma v_central (n : ℕ) :
    v (n+1).centralBinom + v (n+1) = 1 + v n.centralBinom := by
  have h := congrArg v (Nat.succ_mul_centralBinom_succ n)
  rw [v_mul (by omega) (Nat.centralBinom_ne_zero _),
    v_mul (by omega) (Nat.centralBinom_ne_zero _),
    v_mul (by decide) (by omega), v_two, v_odd, add_zero] at h
  omega

private lemma v_central_le (n : ℕ) (hn : 2 ≤ n) : v n.centralBinom + 3 ≤ 2*n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n < 2
    · have : n = 1 := by omega
      subst n
      have hv : v (1+1).centralBinom = 1 := by
        have h := v_central 1
        have hc : Nat.centralBinom 1 = 2 := by decide
        rw [hc, v_two] at h
        change v (1+1).centralBinom + 1 = 1 + 1 at h
        omega
      omega
    · have := ih (by omega)
      have := v_central n
      omega

private lemma den_pow (a k : ℕ) (ha : a ≠ 0) (hk : v a ≤ k) :
    ((a:ℚ)/2^k).den = 2^(k-v a) := by
  obtain ⟨b, hb⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization ha).2 (le_refl (v a))
  have hb0 : b ≠ 0 := by intro he; apply ha; rw [hb, he, mul_zero]
  have hv := v_mul (a := 2^v a) (b := b) (by positivity) hb0
  rw [← hb, show v (2^v a) = v a from Nat.factorization_pow_self Nat.prime_two] at hv
  have hcop : Nat.Coprime b (2^(k-v a)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    intro hd
    have := Nat.prime_two.factorization_pos_of_dvd hb0 hd
    change 0 < v b at this
    omega
  have hcancel : (a:ℚ)/2^k = (b:ℚ)/2^(k-v a) := by
    conv_lhs => rw [hb, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    conv_lhs => rw [← Nat.add_sub_of_le hk, pow_add]
    field
  rw [hcancel]
  have hd := Rat.den_div_eq_of_coprime (a := (b:ℤ)) (b := ((2^(k-v a):ℕ):ℤ))
    (by positivity) (by simpa using hcop)
  exact Int.ofNat_inj.mp (by push_cast at hd; exact hd)

private def denExponent (n : ℕ) := 2*n - (v n.centralBinom + 3)

private lemma partial_den (n : ℕ) (hn : 2 ≤ n) :
    (partialCat (n-1)).den = 2^denExponent n := by
  rw [partial_eq, show n-1+1 = n by omega, Rat.ofNat_sub_den]
  have h : 8*(n.centralBinom:ℚ)/4^n = (n.centralBinom:ℚ)/2^(2*n-3) := by
    conv_lhs => rw [show (4:ℚ) = 2^2 by norm_num, ← pow_mul,
      show 2*n = 3+(2*n-3) by omega, pow_add]
    norm_num only [show (2:ℚ)^3 = 8 by norm_num]
    field
  rw [h, den_pow _ _ (Nat.centralBinom_ne_zero _) (by have := v_central_le n hn; omega)]
  unfold denExponent
  congr 1
  omega

private lemma denExponent_step (n : ℕ) (hn : 2 ≤ n) : denExponent (n+1) = denExponent n + (1+v (n+1)) := by
  have := v_central n
  have := v_central_le n hn
  have := v_central_le (n+1) (by omega)
  unfold denExponent
  omega

private lemma eta_out (n m : ℕ) (h : n ≤ m) : eta n m = 0 := by
  induction n generalizing m with
  | zero => simp [eta]
  | succ n ih =>
    rcases n with _ | _ | n
    · simp [eta]
    · simp [eta, show m ≠ 1 by omega]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k+2 := ⟨m-2, by omega⟩
      rw [eta, ih _ (by omega), ih _ (by omega)]
      ring

private lemma eta_sum (n : ℕ) :
    rows (n+3) = p (n+3)*c (n+3) +
      q (n+3)*((((n:ℚ)+2)^2-1)*rows (n+2)-((n:ℚ)+2)^2*eta (n+2) 1) := by
  have h₁ : ∑ i ∈ Finset.range (n+1), eta (n+2) (i+1) = rows (n+2) := by
    simp [rows]
  have h₂ : ∑ i ∈ Finset.range (n+1), eta (n+2) (i+2) =
      rows (n+2)-eta (n+2) 1 := by
    have h := h₁
    rw [Finset.sum_range_succ'] at h
    rw [Finset.sum_range_succ, eta_out _ _ (by omega), add_zero]
    simp only [Nat.zero_add] at h
    linarith
  unfold rows at ⊢
  rw [show n+3-1 = n+1+1 by omega, Finset.sum_range_succ']
  simp only [
    Nat.zero_add, eta.eq_5, eta.eq_6]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [h₁, h₂]
  change _ = p (n+3)*c (n+3) + q (n+3)*((((n:ℚ)+2)^2-1)*rows (n+2)-((n:ℚ)+2)^2*eta (n+2) 1)
  ring

private lemma log_step (t : ℕ) (ht : 0 < t) :
    Nat.log 2 (t+1) = Nat.log 2 t + if t+1 = 2^Nat.log 2 (t+1) then 1 else 0 := by
  by_cases h : t+1 = 2^Nat.log 2 (t+1)
  · rw [if_pos h]
    have hlt := (Nat.log_lt_log_succ_iff Nat.one_lt_two ht.ne').2 h.symm
    have hle : Nat.log 2 (t+1) ≤ Nat.log 2 t + 1 := by
      apply Nat.le_of_lt_succ
      apply Nat.log_lt_of_lt_pow (by omega)
      have := Nat.lt_pow_succ_log_self Nat.one_lt_two t
      rw [pow_succ]
      have hh := Nat.two_pow_pos (Nat.log 2 t + 1)
      omega
    omega
  · simpa [h] using ((Nat.log_eq_log_succ_iff Nat.one_lt_two ht.ne').2 (Ne.symm h)).symm

private lemma power_even (t : ℕ) (ht : 1 < t) (h : t = 2^Nat.log 2 t) :
    t % 2 = 0 := by
  have hl : 0 < Nat.log 2 t := Nat.log_pos Nat.one_lt_two ht
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [hk, pow_succ] at h
  omega

private lemma q_step (n : ℕ) :
    q (n+3) = if n+2 = 2^Nat.log 2 (n+2) then 2 else 1 := by
  unfold q
  simp only [show n+3-1 = n+2 by omega, show n+3-2 = n+1 by omega,
    Nat.add_sub_cancel]
  rw [show n+2 = n+1+1 by omega]
  nth_rewrite 1 [log_step (n+1) (by omega)]
  by_cases h : n+1+1 = 2^Nat.log 2 (n+1+1)
  · have hh := power_even _ (by omega) h
    have hn : Even n := ⟨n/2, by omega⟩
    simp only [if_pos h, hn.neg_one_pow, Nat.cast_add, Nat.cast_one]; ring
  · simp only [if_neg h, add_zero, sub_self, mul_zero]

private lemma scale_step (n : ℕ) : scale (n+3) = q (n+3)*scale (n+2) := by
  rw [q_step]
  unfold scale
  rw [show n+3-1 = n+1+1 by omega, show n+2-1 = n+1 by omega]
  nth_rewrite 1 [log_step (n+1) (by omega)]
  by_cases h : n+2 = 2^Nat.log 2 (n+2)
  · simp only [if_pos h, pow_succ]; ring
  · simp only [if_neg h, add_zero, one_mul]

private lemma p_step (n : ℕ) :
    p (n+3) = q (n+3)*p (n+2)*((n:ℚ)+2)*(2*(n:ℚ)+5)/2 := by
  unfold p
  rw [scale_step,
    show 2*(n+3)-1 = (2*(n+2)-1)+1+1 by omega,
    Nat.factorial_succ, Nat.factorial_succ, pow_succ (4:ℚ) (n+2)]
  push_cast [show 2*(n+2)-1 = 2*n+3 by omega]
  ring

/-- The first-column term in the row recurrence cancels against the recurrence for `c`. -/
private lemma row_step (n : ℕ) :
    rows (n+3) = q (n+3)*(((n:ℚ)+3)*((n:ℚ)+1)*rows (n+2)-p (n+2)/2) := by
  have hf : eta (n+2) 1 = p (n+2)*c (n+2) := by
    cases n with
    | zero => norm_num [eta, p, c, scale, Nat.log, Nat.factorial]
    | succ n => rfl
  rw [eta_sum, hf, p_step, c.eq_4]
  have h₁ : (n:ℚ)+2 ≠ 0 := by positivity
  have h₂ : 2*(n:ℚ)+5 ≠ 0 := by positivity
  field_simp
  ring

private def weight (n : ℕ) : ℚ :=
  scale n * (n.factorial:ℚ) * ((n-2).factorial:ℚ) / 2

private lemma weight_step (n : ℕ) :
    weight (n+3) = q (n+3)*(((n:ℚ)+3)*((n:ℚ)+1))*weight (n+2) := by
  unfold weight
  rw [scale_step, show n+3-2 = n+1 by omega, show n+2-2 = n by omega,
    show (n+3).factorial = (n+3)*(n+2).factorial from Nat.factorial_succ (n+2),
    Nat.factorial_succ n]
  push_cast
  ring

private lemma weight_cat (n : ℕ) :
    (((n:ℚ)+3)*((n:ℚ)+1))*weight (n+2)*(catalan (n+2):ℚ)/4^(n+1)
      = p (n+2)/2 := by
  have hf := Nat.add_choose_mul_factorial_mul_factorial (n+2) (n+2)
  rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose,
    show 2*(n+2) = (2*n+3)+1 by omega, Nat.factorial_succ] at hf
  have h : ((n+2).centralBinom:ℚ)*((n+2).factorial:ℚ)*((n+2).factorial:ℚ) =
      (2*(n:ℚ)+4)*((2*n+3).factorial:ℚ) := by exact_mod_cast hf
  nth_rewrite 2 [show (n+2).factorial = (n+2)*(n+1)*n.factorial by
    rw [Nat.factorial_succ, Nat.factorial_succ n]; ring] at h
  push_cast at h
  have h' : ((n+2).centralBinom:ℚ)*((n+2).factorial:ℚ)*((n:ℚ)+1)*(n.factorial:ℚ) =
      2*((2*n+3).factorial:ℚ) := by
    apply mul_left_cancel₀ (show (n:ℚ)+2 ≠ 0 by positivity)
    linear_combination h
  rw [cat_eq]
  unfold weight p
  rw [show n+2-2 = n by omega, show 2*(n+2)-1 = 2*n+3 by omega, pow_succ (4:ℚ) (n+1)]
  push_cast
  field_simp
  linear_combination 4 * ((n:ℚ)+3) * scale (n+2) * h'

private lemma row_eq (n : ℕ) (hn : 2 ≤ n) :
    rows n = -partialCat (n-1)*weight n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  induction k with
  | zero => norm_num [rows, eta, partialCat, weight, scale, Nat.log, Nat.factorial]
  | succ k ih =>
    change rows (k+3) = -partialCat (k+3-1)*weight (k+3)
    rw [row_step, ih (by omega), weight_step, show k+3-1 = k+1+1 by omega]
    have hp : partialCat (k+1+1) = partialCat (k+1)+(catalan (k+2):ℚ)/4^(k+1) := by
      unfold partialCat
      rw [Finset.sum_range_succ]
    rw [hp, show k+2-1 = k+1 by omega, ← weight_cat k]
    ring

private lemma gcd_factor (k : ℕ) :
    Nat.gcd ((k+1)*(k+2)) k = Nat.gcd k 2 := by
  rw [Nat.gcd_comm, show (k+1)*(k+2) = 2 + k*(k+3) by ring,
    Nat.gcd_add_mul_left_right]

private lemma even_den (j : ℕ) (hj : 2 ≤ j) :
    (a045896 (j-2):ℚ) * (2:ℚ)^min 1 (v j) = (j:ℚ)*((j:ℚ)-1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
  have hd : (k+1)*(k+2) ≠ 0 := by positivity
  have hg : Nat.gcd ((k+1)*(k+2)) k = 2^min 1 (v (k+2)) := by
    rw [gcd_factor, Nat.gcd_comm k 2, Nat.gcd_rec 2 k]
    by_cases h : k%2 = 0
    · have hv := Nat.prime_two.factorization_pos_of_dvd (n := k+2) (by omega) (by omega)
      change 0 < v (k+2) at hv
      rw [h, min_eq_left (by omega : 1 ≤ v (k+2))]
      decide
    · have hv : v (k+2) = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
      rw [show k%2 = 1 by omega, hv]
      decide
  have he : a045896 k = (k+1)*(k+2) / Nat.gcd ((k+1)*(k+2)) k := by
    unfold a045896
    have hr : (k:ℚ) / (((k:ℚ)+1)*((k:ℚ)+2)) =
        Rat.divInt (k:ℤ) (((k+1)*(k+2):ℕ):ℤ) := by
      rw [Rat.divInt_eq_div]
      push_cast
      rfl
    rw [hr, Rat.den_divInt]
    simp only [Int.natCast_eq_zero, hd, if_false, Int.natAbs_natCast, Int.gcd_natCast_natCast]
  rw [show k+2-2 = k by omega, he, show (2:ℚ)^min 1 (v (k+2)) =
    ((2^min 1 (v (k+2)):ℕ):ℚ) by push_cast; rfl, ← Nat.cast_mul, ← hg,
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  push_cast
  ring

private lemma q_general (s : ℕ) (hs : 3 ≤ s) :
    q s = if s-1 = 2^Nat.log 2 (s-1) then 2 else 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k+3 := ⟨s-3, by omega⟩
  simpa only [show k+3-1 = k+2 by omega] using q_step k

/-- Multiplying by the growth factor of the Catalan denominator gives the row weight ratio. -/
private lemma sf_step (s : ℕ) (hs : 3 ≤ s) :
    sf s * (2:ℚ)^(1+v s) = q s * (s:ℚ)*((s:ℚ)-2) := by
  unfold sf
  cases h : s%2
  · obtain ⟨j, rfl⟩ : ∃ j, s = 2*j := ⟨s/2, by omega⟩
    have hj : 2 ≤ j := by omega
    rw [if_pos rfl, show 2*j/2 = j by omega, q_general _ hs,
      if_neg (fun he => by have := power_even _ (by omega) he; omega),
      v_mul (by decide) (by omega), v_two, a160467]
    change (a045896 (j-2):ℚ) / ((2^(v j-1):ℕ):ℚ) * 2^(1+(1+v j)) = _
    push_cast
    have hex : 1+(1+v j) = (v j-1) + min 1 (v j) + 2 := by omega
    rw [hex, pow_add, pow_add]
    have he := even_den j hj
    have hn : (2:ℚ)^(v j-1) ≠ 0 := by positivity
    field_simp
    linear_combination he
  · obtain ⟨j, rfl⟩ : ∃ j, s = 2*j+1 := ⟨s/2, by omega⟩
    have hj : 1 ≤ j := by omega
    rw [if_neg (by omega), show (2*j+1)/2 = j by omega,
      a000466, a043529, v_odd, q_general _ hs,
      show 2*j+1-1 = j*2 by omega,
      Nat.log_mul_base Nat.one_lt_two (by omega),
      pow_succ (2:ℕ) (Nat.log 2 j),
      show j-1+1 = j by omega]
    simp only [mul_left_inj' (by decide : (2:ℕ) ≠ 0)]
    by_cases he : j = 2^Nat.log 2 j
    · simp only [if_pos he]
      push_cast
      ring
    · simp only [if_neg he]
      push_cast
      ring

private lemma weight_eq (n : ℕ) (hn : 2 ≤ n) :
    weight n = ((partialCat (n-1)).den:ℚ)*ff n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  clear hn
  induction k with
  | zero =>
    rw [partial_den _ (by omega)]
    have he : denExponent 2 = 0 := by
      have hv := v_central_le 2 (by omega)
      have h := Nat.two_dvd_centralBinom_of_one_le (n := 2) (by omega)
      have h' := Nat.prime_two.factorization_pos_of_dvd (Nat.centralBinom_ne_zero 2) h
      change 0 < v (2:ℕ).centralBinom at h'
      unfold denExponent
      omega
    norm_num [he, weight, scale, Nat.log, Nat.factorial, ff]
  | succ k ih =>
    change weight (k+3) = ((partialCat (k+3-1)).den:ℚ)*ff (k+3)
    rw [weight_step, ih, partial_den (k+2) (by omega), partial_den (k+3) (by omega),
      denExponent_step (k+2) (by omega), Nat.cast_pow, Nat.cast_pow, pow_add, ff.eq_4]
    have h := sf_step (k+3) (by omega)
    push_cast at h ⊢
    linear_combination -(2:ℚ)^denExponent (k+2)*ff (k+2)*h

end OMA.S_oeis_a160466

open OMA.S_oeis_a160466 in
theorem OMA.solution : type_of% @OMA.S_oeis_a160466.main := by
  intro n hn
  rw [row_eq n hn, weight_eq n hn, a119951]
  nth_rewrite 1 [← Rat.num_div_den (partialCat (n-1))]
  have hd : ((partialCat (n-1)).den:ℚ) ≠ 0 := by exact_mod_cast Rat.den_ne_zero _
  field
