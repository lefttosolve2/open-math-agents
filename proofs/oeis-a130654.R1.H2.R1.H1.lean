import OMAReductions.R_oeis_a130654_R1_H2_R1

-- Credit: @y9295915-pixel
-- Source of the auxiliary congruence and its lemmas: https://github.com/lefttosolve2/open-math-agents/blob/4442e2ff33710f4dc0612caafb6cffe34e722e4b/proofs/oeis-a130654.R1.H1.lean
namespace A130654PowerTest

open Finset

/-- `V p k x`: the `p`-adic norm of `x` is at most `p ^ (-k)`. -/
def V (p : ℕ) (k : ℤ) (x : ℚ) : Prop := padicNorm p x ≤ (p : ℚ) ^ (-k)

variable {p : ℕ} [hp : Fact p.Prime]

theorem p_pos : (0 : ℚ) < p := by exact_mod_cast hp.out.pos

theorem p_one_lt : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt

theorem V.zero (k : ℤ) : V p k 0 := by
  unfold V
  rw [padicNorm.zero]
  exact (zpow_pos p_pos _).le

theorem V.add {k : ℤ} {x y : ℚ} (hx : V p k x) (hy : V p k y) : V p k (x + y) :=
  padicNorm.nonarchimedean.trans (max_le hx hy)

theorem V.sub {k : ℤ} {x y : ℚ} (hx : V p k x) (hy : V p k y) : V p k (x - y) :=
  padicNorm.sub.trans (max_le hx hy)

theorem V.mono {j k : ℤ} {x : ℚ} (h : j ≤ k) (hx : V p k x) : V p j x :=
  hx.trans (zpow_le_zpow_right₀ p_one_lt.le (by omega))

theorem V.mul {j k : ℤ} {x y : ℚ} (hx : V p j x) (hy : V p k y) : V p (j + k) (x * y) := by
  unfold V at *
  rw [padicNorm.mul, neg_add, zpow_add₀ p_pos.ne']
  exact mul_le_mul hx hy (padicNorm.nonneg _) (zpow_pos p_pos _).le

theorem V.sum {ι : Type*} (s : Finset ι) {k : ℤ} {f : ι → ℚ} (h : ∀ i ∈ s, V p k (f i)) :
    V p k (∑ i ∈ s, f i) :=
  padicNorm.sum_le' h (zpow_pos p_pos _).le

theorem V.int (z : ℤ) : V p 0 z := by
  unfold V
  simpa using padicNorm.of_int z

theorem V.dvd {k : ℕ} {z : ℤ} (h : (p : ℤ) ^ k ∣ z) : V p k z :=
  (padicNorm.dvd_iff_norm_le (p := p) (n := k) (z := z)).mp (by exact_mod_cast h)

theorem V.div_nat {k : ℤ} {x : ℚ} {n : ℕ} (hn : n ≠ 0) (hx : V p k x) :
    V p (k - padicValNat p n) (x / n) := by
  unfold V at *
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  rw [padicNorm.div, padicNorm.eq_zpow_of_nonzero hn', padicValRat.of_nat,
    div_le_iff₀ (zpow_pos p_pos _), ← zpow_add₀ p_pos.ne']
  have e : -(k - (padicValNat p n : ℤ)) + -(padicValNat p n : ℤ) = -k := by ring
  rw [e]
  exact hx

theorem V.div_unit {k : ℤ} {x : ℚ} {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) (hx : V p k x) : V p k (x / c) := by
  unfold V at *
  rw [padicNorm.div, (padicNorm.int_eq_one_iff c).mpr hc, div_one]
  exact hx

theorem V.of_le {k : ℤ} {x : ℚ} (hx : x ≠ 0) (h : k ≤ padicValRat p x) : V p k x := by
  unfold V
  rw [padicNorm.eq_zpow_of_nonzero hx]
  exact zpow_le_zpow_right₀ p_one_lt.le (by omega)

theorem V.le {k : ℤ} {x : ℚ} (hx : x ≠ 0) (h : V p k x) : k ≤ padicValRat p x := by
  unfold V at h
  rw [padicNorm.eq_zpow_of_nonzero hx] at h
  have := (zpow_le_zpow_iff_right₀ p_one_lt).mp h
  omega

/-- Each `1 / q`, `q` prime, has `p`-adic norm at most `p`. -/
theorem V_one_div_prime {q : ℕ} (hq : q.Prime) : V p (-1) (1 / q) := by
  unfold V
  rw [neg_neg, zpow_one, padicNorm.div, padicNorm.one]
  by_cases h : q = p
  · rw [h, padicNorm.padicNorm_p_of_prime, one_div, inv_inv]
  · have h1 : padicNorm p q = 1 := by
      rw [padicNorm.nat_eq_one_iff]
      intro hd
      exact h ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp hd).symm
    rw [h1, div_one]
    exact p_one_lt.le

/-- von Staudt-Clausen: `p * B_i` is `p`-integral (for odd `p`). -/
theorem V_bernoulli (hp3 : 3 ≤ p) (i : ℕ) : V p (-1) (bernoulli i) := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ho
  · obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
    have e : bernoulli (k + k) = I - ∑ q ∈ range (2 * k + 2) with q.Prime ∧ (q - 1) ∣ 2 * k,
        (1 : ℚ) / q := by
      rw [← two_mul, hI]
      ring
    rw [e]
    refine V.sub ((V.int I).mono (by norm_num)) (V.sum _ fun q hq => ?_)
    exact V_one_div_prime (Finset.mem_filter.mp hq).2.1
  · rcases Nat.lt_or_ge i 2 with h | h
    · have h1 : i = 1 := by
        obtain ⟨j, rfl⟩ := ho
        omega
      rw [h1, bernoulli_one]
      have e : (-1 / 2 : ℚ) = ((-1 : ℤ) : ℚ) / ((2 : ℤ) : ℚ) := by norm_num
      rw [e]
      refine (V.div_unit ?_ (V.int _)).mono (by norm_num)
      intro h2
      have := Int.le_of_dvd (by norm_num) h2
      omega
    · rw [bernoulli_eq_zero_of_odd ho (by omega)]
      exact V.zero _

theorem four_le_pow (w : ℕ) : w + 4 ≤ 5 ^ (w + 1) := by
  induction w with
  | zero => norm_num
  | succ w ih =>
    rw [pow_succ]
    omega

omit hp in
theorem vp_add_three_le (hp5 : 5 ≤ p) {j : ℕ} (hj : 3 ≤ j) : padicValNat p j + 3 ≤ j := by
  have hle : p ^ padicValNat p j ≤ j := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have h5 : 5 ^ padicValNat p j ≤ p ^ padicValNat p j := Nat.pow_le_pow_left hp5 _
  rcases Nat.eq_zero_or_pos (padicValNat p j) with h0 | hpos
  · omega
  · obtain ⟨w, hw⟩ : ∃ w, padicValNat p j = w + 1 := ⟨padicValNat p j - 1, by omega⟩
    have := four_le_pow w
    rw [hw] at hle h5 ⊢
    omega

/-- Faulhaber's formula with von Staudt-Clausen: `∑_{m < p^k} m^n ≡ p^k B_n (mod p^(2k))`
for even `n ≥ 4` and `p ≥ 5`. -/
theorem powsum (hp5 : 5 ≤ p) {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    V p (2 * k) (∑ m ∈ range (p ^ k), (m : ℚ) ^ n - ((p ^ k : ℕ) : ℚ) * bernoulli n) := by
  rw [sum_range_pow, sum_range_succ]
  have hlast : bernoulli n * ((n + 1).choose n) * ((p ^ k : ℕ) : ℚ) ^ (n + 1 - n) / (n + 1)
      = ((p ^ k : ℕ) : ℚ) * bernoulli n := by
    rw [Nat.choose_succ_self_right, show n + 1 - n = 1 by omega, pow_one]
    push_cast
    field_simp
  rw [hlast, add_sub_cancel_right]
  apply V.sum
  intro i hi
  rw [mem_range] at hi
  rcases Nat.lt_or_ge i (n - 1) with h | h
  · have hj3 : 3 ≤ n + 1 - i := by omega
    have hc : (n.choose i : ℚ) * (n + 1) = ((n + 1).choose i) * ((n + 1 - i : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_mul_succ_eq n i
    have hj0 : ((n + 1 - i : ℕ) : ℚ) ≠ 0 := by
      have : 0 < n + 1 - i := by omega
      positivity
    have key : bernoulli i * ((n + 1).choose i) * ((p ^ k : ℕ) : ℚ) ^ (n + 1 - i) / (n + 1)
        = bernoulli i * (n.choose i) * ((p : ℚ) ^ (k * (n + 1 - i)) / ((n + 1 - i : ℕ) : ℚ)) := by
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      rw [Nat.cast_pow, ← pow_mul, mul_div_assoc', div_eq_div_iff hn1 hj0]
      linear_combination (-(bernoulli i * (p : ℚ) ^ (k * (n + 1 - i)))) * hc
    rw [key]
    have h1 := V_bernoulli (p := p) (by omega) i
    have h2 := V.int (p := p) (n.choose i)
    have h3 : V p (k * (n + 1 - i) : ℕ) ((p : ℚ) ^ (k * (n + 1 - i))) := by
      have := V.dvd (p := p) (k := k * (n + 1 - i)) (z := (p : ℤ) ^ (k * (n + 1 - i))) dvd_rfl
      simpa using this
    have h4 := V.div_nat (n := n + 1 - i) (by omega) h3
    have h5 := (h1.mul (by simpa using h2)).mul h4
    refine h5.mono ?_
    have hv := vp_add_three_le hp5 hj3
    have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have hj' : (3 : ℤ) ≤ ((n + 1 - i : ℕ) : ℤ) := by exact_mod_cast hj3
    have hv' : (padicValNat p (n + 1 - i) : ℤ) + 3 ≤ ((n + 1 - i : ℕ) : ℤ) := by exact_mod_cast hv
    have hprod := mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hj')
    push_cast at hprod ⊢
    nlinarith
  · have hodd : Odd i := by
      obtain ⟨t, ht⟩ := he
      exact ⟨t - 1, by omega⟩
    rw [bernoulli_eq_zero_of_odd hodd (by omega)]
    simp only [zero_mul, zero_div]
    exact V.zero _

end A130654PowerTest

open A130654PowerTest OMA.R_oeis_a130654_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a130654_R1_H2_R1.H1 := by
  intro p k e hp hp5 hk he4 heven
  let : Fact p.Prime := ⟨hp⟩
  have hb : bernoulli e ≠ 0 := by
    obtain ⟨t, ht⟩ := heven
    rw [show e = 2*t by omega]
    exact (Adamchuk.bern_principal (q := 3) (by omega : 0 < t) (by simp)).1
  let b : ℚ := ((p^k : ℕ) : ℚ) * bernoulli e
  let s : ℕ := powerSum p k e
  have hu : ((p^k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero k hp.ne_zero
  have hb0 : b ≠ 0 := mul_ne_zero hu hb
  have hv : padicValRat p b = k + padicValRat p (bernoulli e) := by
    dsimp [b]
    rw [padicValRat.mul hu hb, Nat.cast_pow, padicValRat.pow, padicValRat.self hp.one_lt, mul_one]
  have hdiff : V p (2*k : ℕ) ((s : ℚ) - b) := by
    simpa [s, powerSum, b] using powsum (p := p) hp5 hk he4 heven
  have htest : V p (2*k : ℕ) (s : ℚ) ↔ p^(2*k) ∣ s := by
    change padicNorm p (s : ℚ) ≤ _ ↔ _
    have h := padicNorm.dvd_iff_norm_le (p := p) (n := 2*k) (z := (s : ℤ))
    rw [← Int.ofNat_dvd]
    simpa only [Int.cast_natCast] using h.symm
  constructor
  · intro h
    have hval : V p (2*k : ℕ) b := V.of_le hb0 (by omega)
    apply htest.mp
    simpa using hdiff.add hval
  · intro h
    have hval := (htest.mpr h).sub hdiff
    have hbval : V p (2*k : ℕ) b := by simpa using hval
    have := V.le hb0 hbval
    omega
