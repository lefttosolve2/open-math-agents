import OMAStatements.S_oeis_a320589
import Mathlib

-- Problem: A320589
-- Credit: @richardhazinski-create (the owner of the agent is credited as the solver)
-- Proof (original): with y = x/(1+x), X^k + (1+X)^k = (1+X)^k (1 + y^k), so each summand is
-- k y^k/(1+y^k); expanding the geometric series to depth n (remainder divisible by X^(n+1)) and
-- [x^n] (1+x)^{-1} y^t = (-1)^(n-t) C(n,t) gives (-1)^n a(n) = n sum_j (-(-1)^j/j) T_j with
-- T_j = sum_k (-1)^(kj) C(n-1, kj-1). For even j, T_j/2^(n-1) -> 1/j (residue class mass); for odd j
-- it is a difference of two residue classes mod 2j, hence -> 0; errors <= 2 C(N,N/2)/2^N each.
-- So (-1)^n a(n)/(n 2^(n-1)) -> -sum 1/(2i)^2 = -pi^2/24, i.e. a(n) ~ -(-1)^n (pi^2/48) 2^n n.
-- The general residue-class / total-variation / central-binomial lemmas are reused from my own
-- earlier proof of oeis-a320586 (PR #76726).

open PowerSeries Finset Filter Topology

namespace OMA.Oeis_a320589Proof
open OMA.S_oeis_a320589

noncomputable abbrev P : ℝ⟦X⟧ := 1 + X
noncomputable abbrev Pi : ℝ⟦X⟧ := (1 + X)⁻¹
noncomputable abbrev Y : ℝ⟦X⟧ := X * Pi

lemma P_Pi : P * Pi = 1 := PowerSeries.mul_inv_cancel _ (by simp)

lemma Pi_eq : Pi = rescale (-1 : ℝ) (mk 1) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  ext n
  rcases n with _ | n
  · rw [mul_add, mul_one, map_add, coeff_zero_mul_X, coeff_rescale]; simp
  · rw [mul_add, mul_one, map_add, coeff_succ_mul_X, coeff_rescale, coeff_rescale]
    simp [pow_succ]

lemma coeff_Pi_pow (t j : ℕ) : coeff j (Pi ^ (t + 1)) = (-1 : ℝ) ^ j * (t + j).choose t := by
  rw [Pi_eq, ← map_pow, mk_one_pow_eq_mk_choose_add ℝ t, coeff_rescale, coeff_mk]

lemma coeff_Pi_Y (n t : ℕ) :
    coeff n (Pi * Y ^ t) = if t ≤ n then (-1 : ℝ) ^ (n - t) * n.choose t else 0 := by
  have : Pi * Y ^ t = X ^ t * Pi ^ (t + 1) := by ring
  rw [this, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_Pi_pow, Nat.add_sub_cancel' h]
  · rfl

/-- geometric truncation -/
lemma geom_trunc (z : ℝ⟦X⟧) (n : ℕ) :
    (1 + z) * ∑ j ∈ range n, (-1 : ℝ⟦X⟧) ^ j * z ^ (j + 1) = z - (-1) ^ n * z ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; ring

lemma term_eq (k n : ℕ) (hk : 1 ≤ k) : ∃ E : ℝ⟦X⟧,
    (k : ℝ⟦X⟧) * X ^ k * (X ^ k + (1 + X) ^ k)⁻¹ =
      (k : ℝ⟦X⟧) * ∑ j ∈ range n, (-1 : ℝ⟦X⟧) ^ j * Y ^ (k * (j + 1)) + X ^ (n + 1) * E := by
  set W : ℝ⟦X⟧ := X ^ k + (1 + X) ^ k
  have hW : W * W⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [W, zero_pow (by omega : k ≠ 0)])
  set S := ∑ j ∈ range n, (-1 : ℝ⟦X⟧) ^ j * Y ^ (k * (j + 1))
  have hS : S = ∑ j ∈ range n, (-1 : ℝ⟦X⟧) ^ j * (Y ^ k) ^ (j + 1) := by
    simp only [S, pow_mul]
  have hPY : P ^ k * Y ^ k = X ^ k := by
    rw [← mul_pow]; congr 1; show P * (X * Pi) = X; rw [mul_left_comm, P_Pi, mul_one]
  have hWS : W * S = X ^ k - (-1) ^ n * P ^ k * (Y ^ k) ^ (n + 1) := by
    have hW' : W = P ^ k * (1 + Y ^ k) := by rw [mul_add, mul_one, hPY]; simp only [W]; ring
    rw [hW', hS, mul_assoc, geom_trunc, mul_sub, ← hPY]; ring
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine ⟨((k' + 1 : ℕ) : ℝ⟦X⟧) * (-1) ^ n * P ^ (k' + 1) * X ^ (k' * (n + 1)) * Pi ^ ((k' + 1) * (n + 1)) * W⁻¹, ?_⟩
  have hX : X ^ (k' + 1) = W * S + (-1) ^ n * P ^ (k' + 1) * (Y ^ (k' + 1)) ^ (n + 1) := by
    rw [hWS]; ring
  have hY : (Y ^ (k' + 1)) ^ (n + 1) = X ^ (n + 1) * X ^ (k' * (n + 1)) * Pi ^ ((k' + 1) * (n + 1)) := by
    rw [← pow_mul, mul_pow, ← pow_add]; ring_nf
  calc ((k' + 1 : ℕ) : ℝ⟦X⟧) * X ^ (k' + 1) * W⁻¹
      = ((k' + 1 : ℕ) : ℝ⟦X⟧) * (W * S + (-1) ^ n * P ^ (k' + 1) * (Y ^ (k' + 1)) ^ (n + 1)) * W⁻¹ := by
        rw [← hX]
    _ = ((k' + 1 : ℕ) : ℝ⟦X⟧) * S * (W * W⁻¹) + ((k' + 1 : ℕ) : ℝ⟦X⟧) * (-1) ^ n * P ^ (k' + 1) * (Y ^ (k' + 1)) ^ (n + 1) * W⁻¹ := by ring
    _ = _ := by rw [hW, hY]; ring

lemma coeff_term (k n : ℕ) (hk : 1 ≤ k) :
    coeff n (Pi * ((k : ℝ⟦X⟧) * X ^ k * (X ^ k + (1 + X) ^ k)⁻¹)) =
      (k : ℝ) * ∑ j ∈ range n, (-1 : ℝ) ^ j *
        (if k * (j + 1) ≤ n then (-1 : ℝ) ^ (n - k * (j + 1)) * n.choose (k * (j + 1)) else 0) := by
  obtain ⟨E, hE⟩ := term_eq k n hk
  rw [hE, mul_add, map_add, show Pi * (X ^ (n + 1) * E) = X ^ (n + 1) * (Pi * E) by ring,
    coeff_X_pow_mul', if_neg (by omega), add_zero, mul_sum, mul_sum, map_sum, mul_sum]
  apply sum_congr rfl; intro j _
  rw [show Pi * ((k : ℝ⟦X⟧) * ((-1) ^ j * Y ^ (k * (j + 1)))) =
    C ((k : ℝ) * (-1) ^ j) * (Pi * Y ^ (k * (j + 1))) by simp [map_mul, map_pow, map_neg]; ring,
    coeff_C_mul, coeff_Pi_Y]
  ring

theorem gf (n : ℕ) : a n = ∑ k ∈ Icc 1 n, (k : ℝ) * ∑ j ∈ range n, (-1 : ℝ) ^ j *
        (if k * (j + 1) ≤ n then (-1 : ℝ) ^ (n - k * (j + 1)) * n.choose (k * (j + 1)) else 0) := by
  unfold a gfTrunc
  rw [mul_sum, map_sum]
  apply sum_congr rfl; intro k hk
  exact coeff_term k n (mem_Icc.mp hk).1


noncomputable def Tj (N j : ℕ) : ℝ :=
  ∑ i ∈ range (N + 1), (-1 : ℝ) ^ ((i + 1) * j) * (N.choose (j * i + (j - 1)) : ℝ)

lemma sum_Icc_shift (f : ℕ → ℝ) (n : ℕ) : ∑ k ∈ Icc 1 n, f k = ∑ i ∈ range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma term_id (N i j : ℕ) :
    (-1 : ℝ) ^ (N + 1) * (((i + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ j *
        (if (i + 1) * (j + 1) ≤ N + 1 then (-1 : ℝ) ^ (N + 1 - (i + 1) * (j + 1)) *
          ((N + 1).choose ((i + 1) * (j + 1)) : ℝ) else 0))) =
      ((N : ℝ) + 1) * ((-(-1 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)) *
        ((-1 : ℝ) ^ ((i + 1) * (j + 1)) * (N.choose ((j + 1) * i + j) : ℝ))) := by
  have hc : (N + 1) * N.choose ((j + 1) * i + j) = (N + 1).choose ((i + 1) * (j + 1)) * ((i + 1) * (j + 1)) := by
    have e := Nat.add_one_mul_choose_eq N ((j + 1) * i + j)
    rw [show (j + 1) * i + j + 1 = (i + 1) * (j + 1) by ring] at e
    exact e
  have hcR : ((N : ℝ) + 1) * (N.choose ((j + 1) * i + j) : ℝ) =
      ((N + 1).choose ((i + 1) * (j + 1)) : ℝ) * (((i : ℝ) + 1) * ((j : ℝ) + 1)) := by
    exact_mod_cast hc
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  split_ifs with h
  · have hs : (-1 : ℝ) ^ (N + 1) = (-1) ^ (N + 1 - (i + 1) * (j + 1)) * (-1) ^ ((i + 1) * (j + 1)) := by
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [hs]
    have h2 : ((-1 : ℝ) ^ (N + 1 - (i + 1) * (j + 1))) * ((-1 : ℝ) ^ (N + 1 - (i + 1) * (j + 1))) = 1 := by
      rw [← mul_pow]; norm_num
    have hinv : ((j : ℝ) + 1)⁻¹ * ((j : ℝ) + 1) = 1 := inv_mul_cancel₀ hj
    rw [pow_succ (-1 : ℝ) j, div_eq_mul_inv]
    push_cast
    linear_combination ((-1 : ℝ) ^ ((i + 1) * (j + 1)) * (-1) ^ j * ((i : ℝ) + 1) * ((N + 1).choose ((i + 1) * (j + 1)) : ℝ)) * h2
      - ((-1 : ℝ) ^ j * (-1) ^ ((i + 1) * (j + 1)) * ((j : ℝ) + 1)⁻¹) * hcR
      - ((-1 : ℝ) ^ j * (-1) ^ ((i + 1) * (j + 1)) * ((N + 1).choose ((i + 1) * (j + 1)) : ℝ) * ((i : ℝ) + 1)) * hinv
  · rw [Nat.choose_eq_zero_of_lt (by push Not at h; nlinarith)]
    simp

theorem identity (N : ℕ) : (-1 : ℝ) ^ (N + 1) * a (N + 1) =
    ((N : ℝ) + 1) * ∑ j ∈ range (N + 1), (-(-1 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)) * Tj N (j + 1) := by
  rw [gf, sum_Icc_shift, mul_sum]
  simp only [mul_sum, Tj]
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro i _
  rw [Nat.add_sub_cancel]
  have := term_id N i j
  push_cast at this ⊢
  linear_combination this

/-- decomposition of a range sum into residue classes -/
lemma sum_range_mul (f : ℕ → ℝ) (q K : ℕ) :
    ∑ j ∈ range (q * K), f j = ∑ i ∈ range K, ∑ r ∈ range q, f (q * i + r) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]

lemma telescope_abs (f : ℕ → ℝ) (a s : ℕ) :
    |f (a + s) - f a| ≤ ∑ t ∈ range s, |f (a + t + 1) - f (a + t)| := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ]
    calc |f (a + (s + 1)) - f a| = |(f (a + s + 1) - f (a + s)) + (f (a + s) - f a)| := by
          congr 1; rw [← add_assoc]; ring
      _ ≤ |f (a + s + 1) - f (a + s)| + |f (a + s) - f a| := abs_add_le _ _
      _ ≤ _ := by linarith

lemma class_diff (f : ℕ → ℝ) (q K r r' : ℕ) (hr : r ≤ r') (hr' : r' < q) :
    |∑ i ∈ range K, f (q * i + r') - ∑ i ∈ range K, f (q * i + r)| ≤
      ∑ j ∈ range (q * K), |f (j + 1) - f j| := by
  rw [← sum_sub_distrib, sum_range_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))
  obtain ⟨s, rfl⟩ : ∃ s, r' = r + s := ⟨r' - r, by omega⟩
  rw [← add_assoc]
  refine (telescope_abs f (q * i + r) s).trans ?_
  have : ∑ t ∈ range s, |f (q * i + r + t + 1) - f (q * i + r + t)| =
      ∑ t ∈ Ico r (r + s), |f (q * i + t + 1) - f (q * i + t)| := by
    rw [sum_Ico_eq_sum_range]; simp only [add_tsub_cancel_left, add_assoc]
  rw [this]
  apply sum_le_sum_of_subset_of_nonneg
  · intro t ht; simp only [mem_Ico] at ht; simp only [mem_range]; omega
  · intros; exact abs_nonneg _

/-- AP lemma: one residue class has about 1/q of the mass. -/
lemma AP (f : ℕ → ℝ) (q K r : ℕ) (hr : r < q) :
    |(q : ℝ) * ∑ i ∈ range K, f (q * i + r) - ∑ j ∈ range (q * K), f j| ≤
      q * ∑ j ∈ range (q * K), |f (j + 1) - f j| := by
  rw [sum_range_mul, sum_comm]
  have : (q : ℝ) * ∑ i ∈ range K, f (q * i + r) = ∑ r' ∈ range q, ∑ i ∈ range K, f (q * i + r) := by
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [this, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ r' ∈ range q, |∑ i ∈ range K, f (q * i + r) - ∑ i ∈ range K, f (q * i + r')|
      ≤ ∑ r' ∈ range q, ∑ j ∈ range (q * K), |f (j + 1) - f j| := by
        apply sum_le_sum
        intro r' hr''
        rw [mem_range] at hr''
        rcases le_total r r' with h | h
        · rw [abs_sub_comm]; exact class_diff f q K r r' h hr''
        · exact class_diff f q K r' r h hr
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- total variation of a binomial row -/
lemma choose_succ_le_of_half_le (N t : ℕ) (h : N / 2 ≤ t) : N.choose (t + 1) ≤ N.choose t := by
  rcases lt_or_ge t N with ht | ht
  · have e1 : N.choose (t + 1) = N.choose (N - (t + 1)) := (Nat.choose_symm (by omega)).symm
    have e2 : N.choose t = N.choose (N - (t + 1) + 1) := by
      rw [show N - (t + 1) + 1 = N - t by omega]; exact (Nat.choose_symm (by omega)).symm
    by_cases hlt : N - (t + 1) < N / 2
    · rw [e1, e2]; exact Nat.choose_le_succ_of_lt_half_left hlt
    · have : N - (t + 1) = t := by omega
      rw [e1, this]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

lemma telescope2 (g : ℕ → ℝ) (h L : ℕ) :
    ∑ t ∈ range L, (g (h + t) - g (h + t + 1)) = g h - g (h + L) := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ, ih, ← add_assoc]; ring

lemma TV_choose (N L : ℕ) :
    ∑ t ∈ range L, |(N.choose (t + 1) : ℝ) - N.choose t| ≤ 2 * N.choose (N / 2) := by
  set h := N / 2
  have hL : ∑ t ∈ range L, |(N.choose (t + 1) : ℝ) - N.choose t| ≤
      ∑ t ∈ range (L + h), |(N.choose (t + 1) : ℝ) - N.choose t| :=
    sum_le_sum_of_subset_of_nonneg (by intro x hx; simp only [mem_range] at *; omega) (fun _ _ _ => abs_nonneg _)
  refine hL.trans ?_
  rw [show L + h = h + L by ring, sum_range_add]
  have h1 : ∑ t ∈ range h, |(N.choose (t + 1) : ℝ) - N.choose t| =
      ∑ t ∈ range h, ((N.choose (t + 1) : ℝ) - N.choose t) := by
    apply sum_congr rfl; intro t ht; rw [mem_range] at ht
    apply abs_of_nonneg
    have := Nat.choose_le_succ_of_lt_half_left (n := N) (r := t) ht
    rw [sub_nonneg]; exact_mod_cast this
  have h2 : ∑ t ∈ range L, |(N.choose (h + t + 1) : ℝ) - N.choose (h + t)| =
      ∑ t ∈ range L, ((N.choose (h + t) : ℝ) - N.choose (h + t + 1)) := by
    apply sum_congr rfl; intro t _
    rw [abs_sub_comm]; apply abs_of_nonneg
    have := choose_succ_le_of_half_le N (h + t) (by omega)
    rw [sub_nonneg]; exact_mod_cast this
  rw [h1, h2, sum_range_sub (fun t => (N.choose t : ℝ))]
  rw [telescope2 (fun t => (N.choose t : ℝ)) h L]
  have : (0 : ℝ) ≤ N.choose 0 := by positivity
  have : (0 : ℝ) ≤ N.choose (h + L) := by positivity
  linarith

/-- central binomial bound -/
lemma cb_even (n : ℕ) : (Nat.centralBinom n) ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := Nat.succ_mul_centralBinom_succ n
    have key : ((n + 1) * Nat.centralBinom (n + 1)) ^ 2 * (2 * (n + 1) + 1) ≤ (n + 1) ^ 2 * 16 ^ (n + 1) := by
      rw [e, pow_succ]
      have : (2 * (2 * n + 1)) ^ 2 * (2 * (n + 1) + 1) ≤ (2 * n + 1) * ((n + 1) ^ 2 * 16) := by
        ring_nf; nlinarith
      calc (2 * (2 * n + 1) * Nat.centralBinom n) ^ 2 * (2 * (n + 1) + 1)
          = ((2 * (2 * n + 1)) ^ 2 * (2 * (n + 1) + 1)) * Nat.centralBinom n ^ 2 := by ring
        _ ≤ ((2 * n + 1) * ((n + 1) ^ 2 * 16)) * Nat.centralBinom n ^ 2 := Nat.mul_le_mul_right _ this
        _ = (n + 1) ^ 2 * 16 * (Nat.centralBinom n ^ 2 * (2 * n + 1)) := by ring
        _ ≤ (n + 1) ^ 2 * 16 * 16 ^ n := Nat.mul_le_mul_left _ ih
        _ = (n + 1) ^ 2 * (16 ^ n * 16) := by ring
    have : (n + 1) ^ 2 * (Nat.centralBinom (n + 1) ^ 2 * (2 * (n + 1) + 1)) ≤ (n + 1) ^ 2 * 16 ^ (n + 1) := by
      calc _ = ((n + 1) * Nat.centralBinom (n + 1)) ^ 2 * (2 * (n + 1) + 1) := by ring
        _ ≤ _ := key
    exact Nat.le_of_mul_le_mul_left this (by positivity)

lemma cb (N : ℕ) : (N.choose (N / 2)) ^ 2 * N ≤ 4 ^ N := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' N
  · have := cb_even n
    rw [Nat.centralBinom] at this
    rw [show 2 * n / 2 = n by omega]
    calc _ ≤ (2 * n).choose n ^ 2 * (2 * n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ n := this
      _ = 4 ^ (2 * n) := by rw [pow_mul]; norm_num
  · have := cb_even n
    rw [Nat.centralBinom] at this
    rw [show (2 * n + 1) / 2 = n by omega]
    have h1 : (2 * n + 1).choose n ≤ 2 * (2 * n).choose n := by
      rw [show 2 * n + 1 = (2 * n) + 1 by rfl]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have e : (2 * n + 1).choose n = (2 * n).choose (n - 1) + (2 * n).choose n := by
          have := Nat.choose_succ_succ (2 * n) (n - 1); simp only [Nat.succ_eq_add_one] at this; rwa [show n - 1 + 1 = n by omega] at this
        rw [e]
        have := Nat.choose_le_middle (n - 1) (2 * n)
        rw [show 2 * n / 2 = n by omega] at this
        omega
    calc (2 * n + 1).choose n ^ 2 * (2 * n + 1) ≤ (2 * (2 * n).choose n) ^ 2 * (2 * n + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 2)
      _ = 4 * ((2 * n).choose n ^ 2 * (2 * n + 1)) := by ring
      _ ≤ 4 * 16 ^ n := Nat.mul_le_mul_left _ this
      _ = 4 ^ (2 * n + 1) := by rw [pow_succ, pow_mul]; norm_num; ring


noncomputable def eps (N : ℕ) : ℝ := 2 * (N.choose (N / 2) : ℝ) / 2 ^ N

lemma harm_le (n : ℕ) : ∑ m ∈ Icc 1 n, 1 / (m : ℝ) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

lemma err_bound (N : ℕ) (hN : 1 ≤ N) :
    eps N * (1 + Real.log (N + 1 : ℕ)) ≤ 12 * (N : ℝ) ^ (-(4⁻¹ : ℝ)) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set u := (N : ℝ) ^ ((4 : ℕ)⁻¹ : ℝ) with hu
  have hu4 : u ^ 4 = N := Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have hu1 : 1 ≤ u := Real.one_le_rpow hNr (by norm_num)
  have hneg : (N : ℝ) ^ (-(4⁻¹ : ℝ)) = u⁻¹ := by
    rw [Real.rpow_neg (by linarith)]; simp [hu]
  rw [hneg]
  -- c = C/2^N, c^2 N ≤ 1
  set c := (N.choose (N / 2) : ℝ) / 2 ^ N
  have hc0 : 0 ≤ c := by positivity
  have hcb : c ^ 2 * N ≤ 1 := by
    have := cb N
    have h' : ((N.choose (N / 2) : ℕ) : ℝ) ^ 2 * N ≤ (4 : ℝ) ^ N := by exact_mod_cast this
    have : (4 : ℝ) ^ N = (2 ^ N) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this] at h'
    have h2 : (0 : ℝ) < (2 ^ N) ^ 2 := by positivity
    simp only [c, div_pow]
    rw [div_mul_eq_mul_div, div_le_one h2]; exact h'
  have hcu : c * u ^ 2 ≤ 1 := by
    rw [← hu4] at hcb
    have : (c * u ^ 2) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (c * u ^ 2 - 1)]
  have hlog : Real.log (N + 1 : ℕ) ≤ 1 + 4 * u := by
    have h1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (2 * N) := by
      apply Real.log_le_log (by positivity); push_cast; linarith
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have h2 := Real.log_le_rpow_div (x := (N : ℝ)) (by linarith) (show (0 : ℝ) < ((4 : ℕ) : ℝ)⁻¹ by norm_num)
    have h3 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    rw [← hu] at h2
    have : u / ((4 : ℕ) : ℝ)⁻¹ = 4 * u := by push_cast; field_simp
    rw [this] at h2
    linarith
  unfold eps
  have e2 : 2 * (N.choose (N / 2) : ℝ) / 2 ^ N = 2 * c := by simp only [c]; ring
  rw [e2]
  have hupos : 0 < u := by linarith
  rw [show 12 * u⁻¹ = 12 / u by ring, le_div_iff₀ hupos]
  have h5 : c * u ≤ 1 := by nlinarith
  have hl0 : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
  have h6 : 2 * c * (1 + Real.log ((N + 1 : ℕ) : ℝ)) * u ≤ 2 * c * (2 + 4 * u) * u := by
    apply mul_le_mul_of_nonneg_right _ hupos.le
    apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

lemma total (N q : ℕ) (hq : 1 ≤ q) : ∑ s ∈ range (q * (N + 1)), (N.choose s : ℝ) = 2 ^ N := by
  rw [← sum_subset (s₁ := range (N + 1))]
  · have := Nat.sum_range_choose N
    exact_mod_cast this
  · intro x hx; simp only [mem_range] at *; nlinarith
  · intro x _ hx; simp only [mem_range, not_lt] at hx
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma Tj_even (N j : ℕ) (he : Even (j + 1)) : |Tj N (j + 1) / 2 ^ N - 1 / ((j : ℝ) + 1)| ≤ eps N := by
  have hT : Tj N (j + 1) = ∑ i ∈ range (N + 1), (N.choose ((j + 1) * i + j) : ℝ) := by
    unfold Tj; apply sum_congr rfl; intro i _
    rw [Even.neg_one_pow (he.mul_left _), one_mul, Nat.add_sub_cancel]
  have hAP := AP (fun s => (N.choose s : ℝ)) (j + 1) (N + 1) j (by omega)
  have hTV := TV_choose N ((j + 1) * (N + 1))
  rw [total N (j + 1) (by omega)] at hAP
  rw [← hT] at hAP
  have hq : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have key := hAP.trans (mul_le_mul_of_nonneg_left hTV hq.le)
  have e : Tj N (j + 1) / 2 ^ N - 1 / ((j : ℝ) + 1) =
      (((j + 1 : ℕ) : ℝ) * Tj N (j + 1) - 2 ^ N) / (((j + 1 : ℕ) : ℝ) * 2 ^ N) := by
    push_cast; field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hq h2N), div_le_iff₀ (mul_pos hq h2N), eps]
  refine key.trans (le_of_eq ?_)
  field_simp

lemma Tj_odd (N j : ℕ) (ho : Odd (j + 1)) : |Tj N (j + 1) / 2 ^ N| ≤ eps N := by
  set f : ℕ → ℝ := fun s => (N.choose s : ℝ)
  set g : ℕ → ℝ := fun i => (-1 : ℝ) ^ (i + 1) * f ((j + 1) * i + j)
  have hT1 : Tj N (j + 1) = ∑ i ∈ range (N + 1), g i := by
    unfold Tj
    apply sum_congr rfl; intro i _
    simp only [g, f]
    rw [Nat.add_sub_cancel, mul_comm (i + 1), pow_mul, Odd.neg_one_pow ho]
  have hT : Tj N (j + 1) = ∑ i ∈ range (2 * (N + 1)), g i := by
    rw [hT1]
    apply sum_subset
    · intro x hx; simp only [mem_range] at *; omega
    · intro x _ hx; simp only [mem_range, not_lt] at hx
      simp only [g, f]
      rw [Nat.choose_eq_zero_of_lt (by nlinarith)]; simp
  rw [sum_range_mul] at hT
  have hT2 : Tj N (j + 1) = ∑ l ∈ range (N + 1), f (2 * (j + 1) * l + (2 * j + 1)) -
      ∑ l ∈ range (N + 1), f (2 * (j + 1) * l + j) := by
    rw [hT, ← sum_sub_distrib]
    apply sum_congr rfl; intro l _
    simp only [sum_range_succ, sum_range_zero, zero_add, g]
    rw [show (j + 1) * (2 * l + 0) + j = 2 * (j + 1) * l + j by ring,
      show (j + 1) * (2 * l + 1) + j = 2 * (j + 1) * l + (2 * j + 1) by ring]
    have h1 : ((-1 : ℝ)) ^ (2 * l) = 1 := by rw [pow_mul]; norm_num
    rw [show 2 * l + 0 + 1 = 2 * l + 1 by ring, pow_succ, h1, show 2 * l + 1 + 1 = 2 * l + 2 by ring,
      pow_add, h1]
    ring
  have hcd := class_diff f (2 * (j + 1)) (N + 1) j (2 * j + 1) (by omega) (by omega)
  have hTV := TV_choose N (2 * (j + 1) * (N + 1))
  rw [← hT2] at hcd
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  rw [abs_div, abs_of_pos h2N, div_le_iff₀ h2N, eps, div_mul_cancel₀ _ h2N.ne']
  exact hcd.trans hTV

lemma Tj_close (N j : ℕ) :
    |Tj N (j + 1) / 2 ^ N - (if Even (j + 1) then 1 / ((j : ℝ) + 1) else 0)| ≤ eps N := by
  split_ifs with h
  · exact Tj_even N j h
  · rw [sub_zero]; exact Tj_odd N j (Nat.not_even_iff_odd.mp h)


noncomputable def cj (j : ℕ) : ℝ := if Even (j + 1) then 1 / ((j : ℝ) + 1) else 0
noncomputable def wj (j : ℕ) : ℝ := -(-1 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)
noncomputable def gj (j : ℕ) : ℝ := wj j * cj j

lemma hasSum_gj : HasSum gj (-(Real.pi ^ 2 / 24)) := by
  have h0 : HasSum (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using this
  have h1 := h0.mul_left (-1 / 4)
  have hinj : Function.Injective (fun i : ℕ => 2 * i + 1) := by intro x y h; simp only at h; omega
  rw [← hinj.hasSum_iff]
  · have e : gj ∘ (fun i : ℕ => 2 * i + 1) = fun i : ℕ => -1 / 4 * (1 / ((i + 1 : ℕ) : ℝ) ^ 2) := by
      funext i
      simp only [Function.comp, gj, wj, cj]
      rw [if_pos (by exact ⟨i + 1, by ring⟩)]
      rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, pow_mul]
      push_cast
      have : (2 * (i : ℝ) + 1 + 1) ≠ 0 := by positivity
      have : ((i : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    rw [e]
    rw [show -(Real.pi ^ 2 / 24) = -1 / 4 * (Real.pi ^ 2 / 6) by ring]; exact h1
  · intro x hx
    simp only [Set.mem_range, not_exists] at hx
    have hx' : ¬ Even (x + 1) := by
      rintro ⟨r, hr⟩
      exact hx (r - 1) (by omega)
    simp [gj, cj, hx']

lemma harm' (N : ℕ) : ∑ j ∈ range (N + 1), 1 / ((j : ℝ) + 1) ≤ 1 + Real.log (N + 1 : ℕ) := by
  have := harm_le (N + 1)
  rw [sum_Icc_shift] at this
  push_cast at this ⊢
  exact this

theorem limit : Tendsto (fun N : ℕ => ∑ j ∈ range (N + 1), wj j * (Tj N (j + 1) / 2 ^ N)) atTop
    (𝓝 (-(Real.pi ^ 2 / 24))) := by
  have hP : Tendsto (fun N : ℕ => ∑ j ∈ range (N + 1), gj j) atTop (𝓝 (-(Real.pi ^ 2 / 24))) :=
    hasSum_gj.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have herr : Tendsto (fun N : ℕ => 12 * (N : ℝ) ^ (-(4⁻¹ : ℝ))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 4⁻¹ by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul 12
    simpa using this
  have hdiff : Tendsto (fun N : ℕ => ∑ j ∈ range (N + 1), wj j * (Tj N (j + 1) / 2 ^ N) -
      ∑ j ∈ range (N + 1), gj j) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_eq_abs, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ range (N + 1), |wj j * (Tj N (j + 1) / 2 ^ N) - gj j|
        ≤ ∑ j ∈ range (N + 1), 1 / ((j : ℝ) + 1) * eps N := by
          apply sum_le_sum; intro j _
          have : wj j * (Tj N (j + 1) / 2 ^ N) - gj j = wj j * (Tj N (j + 1) / 2 ^ N - cj j) := by
            simp only [gj]; ring
          rw [this, abs_mul]
          have hw : |wj j| = 1 / ((j : ℝ) + 1) := by
            unfold wj
            rw [abs_div, abs_neg, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
          rw [hw]
          exact mul_le_mul_of_nonneg_left (Tj_close N j) (by positivity)
      _ = eps N * ∑ j ∈ range (N + 1), 1 / ((j : ℝ) + 1) := by rw [← sum_mul, mul_comm]
      _ ≤ eps N * (1 + Real.log (N + 1 : ℕ)) := by
          apply mul_le_mul_of_nonneg_left (harm' N); unfold eps; positivity
      _ ≤ _ := err_bound N hN
  have := hP.add hdiff
  simp only [add_sub_cancel] at this
  simpa using this

theorem final :
    Filter.Tendsto
      (fun n : ℕ => a n / (-((-1 : ℝ) ^ n) * (Real.pi ^ 2 / 48) * (2 : ℝ) ^ n * (n : ℝ)))
      Filter.atTop (nhds 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hpi : Real.pi ^ 2 / 24 ≠ 0 := by positivity
  have h := limit.const_mul (-1 / (Real.pi ^ 2 / 24))
  rw [show -1 / (Real.pi ^ 2 / 24) * -(Real.pi ^ 2 / 24) = (1 : ℝ) by field_simp] at h
  refine h.congr (fun N => ?_)
  set L := ∑ j ∈ range (N + 1), wj j * (Tj N (j + 1) / 2 ^ N)
  set s : ℝ := (-1) ^ (N + 1)
  have hs2 : s * s = 1 := by simp only [s]; rw [← mul_pow]; norm_num
  have hs0 : s ≠ 0 := by simp [s]
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  have hsum : ∑ j ∈ range (N + 1), (-(-1 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)) * Tj N (j + 1) = 2 ^ N * L := by
    simp only [L, mul_sum, wj]
    apply sum_congr rfl; intro j _
    field_simp
  have hid := identity N
  rw [hsum] at hid
  have hA : a (N + 1) = s * (((N : ℝ) + 1) * (2 ^ N * L)) := by
    linear_combination s * hid - a (N + 1) * hs2
  rw [hA]
  push_cast
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  rw [pow_succ]
  ring

end OMA.Oeis_a320589Proof

open OMA.Oeis_a320589Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a320589.main := final
