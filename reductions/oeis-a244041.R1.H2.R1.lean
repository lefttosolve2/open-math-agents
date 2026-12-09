import OMAReductions.R_oeis_a244041_R1

/-! The conjecture asks for a positive proportion of nonzero base-4/3 digits.
This reduction isolates integers with the lowest nonzero-digit counts at each
scale. Ties are counted together. The original statement is due to @max-otc
and the digit-count formulation to @perturbedmuffin. -/

namespace OMA.R_oeis_a244041_R1_H2_R1

open Filter
open OMA.R_oeis_a244041_R1

/-- Below half the scale index in nonzero digits, an integer belongs to a small
initial segment when all numbers below the scale limit are ranked by digit count. -/
def H1 : Prop :=
  let nz := fun n : ℕ => ((Finset.range n).filter fun i =>
    (fun m : ℕ => 3 * (m / 4))^[i] n % 4 ≠ 0).card
  ∀ k n : ℕ, 2 * nz n ≤ k →
    ((Finset.range (4^k)).filter fun m => nz m ≤ nz n).card * 2^k ≤ 7^k

/-- The uniform proportion on integers in the lowest ranks of their own scale. -/
def H2 : Prop :=
  let f := fun m : ℕ => 3 * (m / 4)
  let nz := fun n : ℕ => ((Finset.range n).filter fun i => f^[i] n % 4 ≠ 0).card
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    let k := Nat.log 4 n + 1
    ((Finset.range (4^k)).filter fun m => nz m ≤ nz n).card * 2^k ≤ 7^k →
    c * (((Finset.range n).filter fun i => f^[i] n ≠ 0).card : ℝ) ≤ nz n

private theorem sum_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ n ∈ Finset.range (m * 4), f n =
      ∑ r ∈ Finset.range 4, ∑ q ∈ Finset.range m, f (4*q+r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ (n := m)]
    rw [Finset.sum_add_distrib]
    simp [Nat.mul_comm]

private theorem residue_sum (a b : ℕ) (ha : a % 2 = 1) :
    (∑ r ∈ Finset.range 4, (if (a*r+b) % 4 = 0 then 4 else 1 : ℕ)) = 7 := by
  let c := a % 4
  let d := b % 4
  have hc : c = 1 ∨ c = 3 := by dsimp [c]; omega
  have hd : d ≤ 3 := by dsimp [d]; omega
  have hr (r : ℕ) : (a*r+b) % 4 = (c*r+d) % 4 := by
    dsimp [c,d]
    simp [Nat.add_mod, Nat.mul_mod]
  simp_rw [hr]
  rcases hc with h | h <;> rw [h] <;> interval_cases d <;> decide

section

variable (zeros : ℕ → ℕ → ℕ) (hz : ∀ n, zeros 0 n = 0)
  (hs : ∀ i n, zeros (i+1) n = (if n % 4 = 0 then 1 else 0) + zeros i (3 * (n/4)))

include hz hs

/-- An exact moment identity on every odd arithmetic progression of length 4^k. -/
theorem zero_digit_moment (k a b : ℕ) (ha : a % 2 = 1) :
    ∑ n ∈ Finset.range (4^k), 4 ^ zeros k (a*n+b) = 7^k := by
  induction k generalizing a b with
  | zero => simp [hz]
  | succ k ih =>
    rw [pow_succ, sum_blocks]
    have inner (r : ℕ) :
        (∑ q ∈ Finset.range (4^k), 4 ^ zeros (k+1) (a*(4*q+r)+b)) =
          (if (a*r+b)%4 = 0 then 4 else 1) * 7^k := by
      have rearr (q : ℕ) : a*(4*q+r)+b = a*r+b+4*(a*q) := by ring
      have digit (q : ℕ) : (a*(4*q+r)+b)%4 = (a*r+b)%4 := by rw [rearr]; omega
      have next (q : ℕ) : 3 * ((a*(4*q+r)+b)/4) = (3*a)*q + 3*((a*r+b)/4) := by
        rw [rearr, Nat.add_mul_div_left _ _ (by decide : 0 < 4)]
        ring
      simp_rw [hs, digit, next, pow_add]
      rw [← Finset.mul_sum, ih (3*a) (3*((a*r+b)/4)) (by omega)]
      split_ifs <;> simp
    simp_rw [inner]
    rw [← Finset.sum_mul, residue_sum a b ha, pow_succ, mul_comm]

/-- At most a (7/8)^k fraction of any such progression has half or more zero digits. -/
theorem many_zero_bound (k a b : ℕ) (ha : a % 2 = 1) :
    ((Finset.range (4^k)).filter (fun n => k ≤ 2 * zeros k (a*n+b))).card * 2^k ≤ 7^k := by
  let S := (Finset.range (4^k)).filter (fun n => k ≤ 2 * zeros k (a*n+b))
  calc S.card * 2^k = ∑ _n ∈ S, 2^k := by simp
       _ ≤ ∑ n ∈ S, 4 ^ zeros k (a*n+b) := by
         apply Finset.sum_le_sum
         intro n hn
         have h := (Finset.mem_filter.mp hn).2
         calc 2^k ≤ 2^(2*zeros k (a*n+b)) := Nat.pow_le_pow_right (by decide) h
              _ = 4 ^ zeros k (a*n+b) := by rw [pow_mul]; norm_num
       _ ≤ ∑ n ∈ Finset.range (4^k), 4 ^ zeros k (a*n+b) :=
         Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
       _ = 7^k := zero_digit_moment zeros hz hs k a b ha

end


private theorem zeros_and_nonzeros (k n : ℕ) :
    let f := fun m : ℕ => 3 * (m / 4)
    let z := ((Finset.range k).filter fun i => f^[i] n % 4 = 0).card
    let nz := ((Finset.range n).filter fun i => f^[i] n % 4 ≠ 0).card
    k ≤ z + nz := by
  dsimp only
  let f := fun m : ℕ => 3 * (m / 4)
  have sub : ((Finset.range k).filter fun i => f^[i] n % 4 ≠ 0) ⊆
      ((Finset.range n).filter fun i => f^[i] n % 4 ≠ 0) := by
    intro i hi
    obtain ⟨_, h⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h⟩
    by_contra! hi
    have h0 : f^[i] n = 0 := Nat.eq_zero_of_le_zero (by
      simpa only [Nat.sub_eq_zero_of_le hi] using iter_le n i)
    simp [h0] at h
  have tot := Finset.card_filter_add_card_filter_not
    (s := Finset.range k) (fun i => f^[i] n % 4 = 0)
  rw [Finset.card_range] at tot
  exact tot.symm.trans_le (Nat.add_le_add_left (Finset.card_le_card sub) _)

/-- The counting branch is unconditional. -/
theorem low_digit_rank : H1 := by
  let f := fun m : ℕ => 3 * (m / 4)
  let z := fun k n : ℕ => ((Finset.range k).filter fun i => f^[i] n % 4 = 0).card
  let nz := fun n : ℕ => ((Finset.range n).filter fun i => f^[i] n % 4 ≠ 0).card
  have hz : ∀ n, z 0 n = 0 := by simp [z]
  have hs (k n : ℕ) : z (k+1) n = (if n%4 = 0 then 1 else 0) + z k (3*(n/4)) := by
    simp only [z, Finset.card_filter, Finset.sum_range_succ', Function.iterate_succ_apply,
      Function.iterate_zero_apply]
    exact Nat.add_comm _ _
  change ∀ k n : ℕ, 2*nz n ≤ k →
    ((Finset.range (4^k)).filter fun m => nz m ≤ nz n).card * 2^k ≤ 7^k
  intro k n hn
  have sub : ((Finset.range (4^k)).filter fun m => nz m ≤ nz n) ⊆
      ((Finset.range (4^k)).filter fun m => k ≤ 2*z k m) := by
    intro m hm
    obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hm
    have hsum : k ≤ z k m + nz m := zeros_and_nonzeros k m
    exact Finset.mem_filter.mpr ⟨hmem, by omega⟩
  have h := many_zero_bound z hz hs k 1 0 (by decide)
  simp only [one_mul, add_zero] at h
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card sub)).trans h

/-- The inclusive rank convention keeps the entire exceptional family within
the advertised budget even when many integers have the same digit count. -/
theorem small_rank_card (score : ℕ → ℕ) (k : ℕ) :
    let U := Finset.range (4^k)
    let E := U.filter (fun n => (U.filter (fun m => score m ≤ score n)).card * 2^k ≤ 7^k)
    E.card * 2^k ≤ 7^k := by
  intro U E
  by_cases he : E.Nonempty
  · obtain ⟨j, hj, hm⟩ := E.exists_max_image score he
    have sub : E ⊆ U.filter (fun m => score m ≤ score j) := by
      intro m h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, hm m h⟩
    exact (Nat.mul_le_mul_right _ (Finset.card_le_card sub)).trans (Finset.mem_filter.mp hj).2
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]



/-- One nonzero digit can at most square the upper bound for the preceding
state. Along a run of zero digits, a factor of three enters at each step. -/
theorem uniform_growth (cost : ℕ → ℕ) (hzero : cost 0 = 0)
    (hstep : ∀ n, cost (3*(n/4)) + (if n%4 = 0 then 0 else 1) ≤ cost n)
    (n t : ℕ) (hdiv : 3^t ∣ n) :
    4 * (n * 2^t + 4) ≤ 16 ^ (2 ^ cost n) := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, hzero]
    let s := 3*(n/4)
    have hs : s < n := by dsimp [s]; omega
    have hc := hstep n
    change cost s + _ ≤ cost n at hc
    by_cases h : n%4 = 0
    · have he : n = 4*(n/4) := by omega
      have hcop : (3^t).Coprime 4 := (by decide : Nat.Coprime 3 4).pow_left t
      have hd : 3^t ∣ n/4 := hcop.dvd_of_dvd_mul_left (he ▸ hdiv)
      have hd' : 3^(t+1) ∣ s := by
        dsimp [s]
        rw [pow_succ, Nat.mul_comm]
        exact Nat.mul_dvd_mul_left 3 hd
      have hi := ih s hs (t+1) hd'
      have he' : n ≤ 2*s := by dsimp [s]; omega
      have hcomp : n*2^t ≤ s*2^(t+1) := by
        rw [pow_succ]
        simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_right (2^t) he'
      simp [h] at hc
      exact (by omega : 4*(n*2^t+4) ≤ 4*(s*2^(t+1)+4)) |>.trans
        (hi.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hc)))
    · have ht : 2^t ≤ n :=
        (Nat.pow_le_pow_left (by decide : 2 ≤ 3) t).trans (Nat.le_of_dvd (by omega) hdiv)
      have hi := ih s hs 0 (by simp)
      simp only [pow_zero, mul_one] at hi
      have hn' : n ≤ 2*s + 3 := by dsimp [s]; omega
      have hsq := Nat.pow_le_pow_left hn' 2
      have hmul := Nat.mul_le_mul_left n ht
      have hg : 4*(n*2^t+4) ≤ (4*(s+4))^2 := by nlinarith
      simp [h] at hc
      calc 4*(n*2^t+4) ≤ (4*(s+4))^2 := hg
           _ ≤ (16^(2^cost s))^2 := Nat.pow_le_pow_left hi 2
           _ = 16^(2^(cost s+1)) := by rw [pow_succ (2:ℕ) (cost s), pow_mul]
           _ ≤ 16^(2^cost n) :=
             Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hc)

/-- A uniform bound for every integer, including all the sparse exceptional
ranks. The exponent is the number of nonzero digits in its whole expansion. -/
theorem size_from_nonzero_digits (n : ℕ) :
    let f := fun m : ℕ => 3 * (m / 4)
    let nz := ((Finset.range n).filter fun i => f^[i] n % 4 ≠ 0).card
    4 * (n + 4) ≤ 16 ^ (2 ^ nz) := by
  let f := fun m : ℕ => 3 * (m / 4)
  let nz := fun k n : ℕ => ((Finset.range k).filter fun i => f^[i] n % 4 ≠ 0).card
  have stable (m k : ℕ) (hle : m ≤ k) : nz k m = nz m m := by
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hi⟩
      refine ⟨?_, hi⟩
      by_contra! hm
      have h0 : f^[i] m = 0 := Nat.eq_zero_of_le_zero (by
        simpa only [Nat.sub_eq_zero_of_le hm] using iter_le m i)
      simp [h0] at hi
    · exact fun h => ⟨h.1.trans_le hle, h.2⟩
  have one (k m : ℕ) : nz (k+1) m = (if m%4 = 0 then 0 else 1) + nz k (f m) := by
    simp only [nz, Finset.card_filter, Finset.sum_range_succ', Function.iterate_succ_apply,
      Function.iterate_zero_apply]
    by_cases h : m % 4 = 0 <;> simp [h, Nat.add_comm] <;>
      apply Finset.sum_congr rfl <;> intro i hi <;> split_ifs <;> simp_all
  have hstep (m : ℕ) :
      nz (f m) (f m) + (if m%4 = 0 then 0 else 1) ≤ nz m m := by
    cases m with
    | zero => simp [f, nz]
    | succ m =>
      rw [one, stable _ m (by dsimp [f]; omega)]
      omega
  simpa only [pow_zero, mul_one] using
    uniform_growth (fun m => nz m m) (by simp [nz]) hstep n 0 (by simp)

/-- In particular there is an explicit finite search interval for any fixed
digit sum. OEIS A364779 and A364780 record the qualitative finiteness. -/
theorem size_from_digit_sum (n : ℕ) :
    4 * (n + 4) ≤ 16 ^ (2 ^ OMA.S_oeis_a244041.a n) :=
  (size_from_nonzero_digits n).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (nonzero_le_a n)))

theorem digit_sum_tends_to_infinity : Tendsto OMA.S_oeis_a244041.a atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (16 ^ (2 ^ b) : ℕ)] with n hn
  by_contra! h
  have hpow := Nat.pow_le_pow_right (n := 16) (by decide)
    (Nat.pow_le_pow_right (n := 2) (by decide) h.le)
  have := size_from_digit_sum n
  omega

/-- The frequency of integers with at most half their scale index in nonzero
digits tends to zero over arbitrary initial intervals. -/
theorem few_nonzero_density_zero :
    let f := fun m : ℕ => 3 * (m / 4)
    let nz := fun n : ℕ => ((Finset.range n).filter fun i => f^[i] n % 4 ≠ 0).card
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun n =>
      2*nz n ≤ Nat.log 4 n + 1).card : ℝ) / N) atTop (nhds 0) := by
  intro f nz
  let K := fun N => Nat.log 4 N + 1
  let E := fun N => (Finset.range N).filter fun n => 2 * nz n ≤ K n
  have bound (N : ℕ) : (E N).card * 2^(K N) ≤ 7^(K N) := by
    by_cases he : (E N).Nonempty
    · obtain ⟨j, hj, hm⟩ := (E N).exists_max_image nz he
      obtain ⟨hjN, hjc⟩ := Finset.mem_filter.mp hj
      have hjk : 2*nz j ≤ K N := hjc.trans
        (Nat.succ_le_succ (Nat.log_mono_right (Finset.mem_range.mp hjN).le))
      have sub : E N ⊆ (Finset.range (4^(K N))).filter fun m => nz m ≤ nz j := by
        intro m h
        have hmN := Finset.mem_range.mp (Finset.mem_filter.mp h).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (hmN.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 4) N)), hm m h⟩
      exact (Nat.mul_le_mul_right _ (Finset.card_le_card sub)).trans (low_digit_rank (K N) j hjk)
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  have hk : Tendsto K atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (4^b)] with N h
    exact (Nat.le_log_of_pow_le (by decide : 1 < 4) h).trans (Nat.le_succ _)
  have hlim : Tendsto (fun N => (4:ℝ)*(7/8:ℝ)^(K N)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (4:ℝ))).mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (7/8:ℝ)) (by norm_num)).comp hk)
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hlim
  filter_upwards [eventually_ge_atTop 1] with N hn
  change ((E N).card : ℝ) / N ≤ 4*(7/8:ℝ)^(K N)
  have h1 : ((E N).card : ℝ)*2^(K N) ≤ 7^(K N) := by exact_mod_cast bound N
  have hscale : (4:ℝ)^(K N) ≤ 4*N := by
    dsimp [K]
    rw [pow_succ, mul_comm]
    gcongr
    exact_mod_cast Nat.pow_log_le_self 4 (by omega : N ≠ 0)
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [div_le_iff₀ hn', div_pow, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc ((E N).card : ℝ)*8^(K N) = (((E N).card : ℝ)*2^(K N))*4^(K N) := by
         rw [mul_assoc, ← mul_pow]; norm_num
       _ ≤ 7^(K N)*(4*N) := mul_le_mul h1 hscale (by positivity) (by positivity)
       _ = _ := by ring

/-- The same density-zero conclusion for the digit sum of OEIS A244041. -/
theorem small_digit_sum_density_zero :
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun n =>
      2 * OMA.S_oeis_a244041.a n ≤ Nat.log 4 n + 1).card : ℝ) / N) atTop (nhds 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ few_nonzero_density_zero
  apply Eventually.of_forall
  intro N
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hN, h⟩ := Finset.mem_filter.mp hn
  have := nonzero_le_a n
  exact Finset.mem_filter.mpr ⟨hN, (Nat.mul_le_mul_left 2 this).trans h⟩

private theorem four_digit_balances (a b : ℕ) (ha : a%2 = 1) :
    let w := fun r : ℕ => 2*(((a*r+b)%4 : ℕ) : ℤ)-3
    (∑ r ∈ Finset.range 4, w r) = 0 ∧ (∑ r ∈ Finset.range 4, w r ^ 2) = 20 := by
  let c := a%4
  let d := b%4
  have hc : c = 1 ∨ c = 3 := by dsimp [c]; omega
  have hd : d ≤ 3 := by dsimp [d]; omega
  have hr (r : ℕ) : (a*r+b)%4 = (c*r+d)%4 := by dsimp [c,d]; simp [Nat.add_mod, Nat.mul_mod]
  dsimp only
  simp_rw [hr]
  rcases hc with h | h <;> rw [h] <;> interval_cases d <;> decide

/-- Twice the sum of the first k digits minus 3k has mean zero and mean
square 5k on every odd-step arithmetic progression of length 4^k. -/
theorem centered_moments (s : ℕ → ℕ → ℤ) (hz : ∀ n, s 0 n = 0)
    (hs : ∀ k n, s (k+1) n = (2*((n%4 : ℕ):ℤ)-3) + s k (3*(n/4)))
    (k a b : ℕ) (ha : a%2 = 1) :
    (∑ n ∈ Finset.range (4^k), s k (a*n+b)) = 0 ∧
      (∑ n ∈ Finset.range (4^k), (s k (a*n+b))^2) = 5*(k:ℤ)*4^k := by
  induction k generalizing a b with
  | zero => simp [hz]
  | succ k ih =>
    let w := fun r : ℕ => 2*(((a*r+b)%4:ℕ):ℤ)-3
    let t := fun r q : ℕ => s k ((3*a)*q + 3*((a*r+b)/4))
    have hv (r q : ℕ) : s (k+1) (a*(4*q+r)+b) = w r + t r q := by
      have rearr : a*(4*q+r)+b = a*r+b + 4*(a*q) := by ring
      rw [hs, rearr]
      dsimp [w,t]
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 4)]
      simp [Nat.mul_add, mul_assoc, Nat.add_comm]
    have hti (r : ℕ) := ih (3*a) (3*((a*r+b)/4)) (by omega)
    have h1 (r : ℕ) : (∑ q ∈ Finset.range (4^k), (w r + t r q)) = w r*4^k := by
      rw [Finset.sum_add_distrib, show (∑ q ∈ Finset.range (4^k), t r q) = 0 from (hti r).1]
      simp [mul_comm]
    have h2 (r : ℕ) : (∑ q ∈ Finset.range (4^k), (w r + t r q)^2) =
        w r^2*4^k + 5*(k:ℤ)*4^k := by
      simp_rw [add_sq, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, show (∑ q ∈ Finset.range (4^k), t r q) = 0 from (hti r).1,
        show (∑ q ∈ Finset.range (4^k), t r q^2) = _ from (hti r).2]
      simp [mul_comm]
    obtain ⟨hw1,hw2⟩ := four_digit_balances a b ha
    change (∑ r ∈ Finset.range 4, w r) = 0 at hw1
    change (∑ r ∈ Finset.range 4, w r^2) = 20 at hw2
    rw [pow_succ (4:ℕ), sum_blocks, sum_blocks]
    simp_rw [hv, h1, h2]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw1, hw2]
    simp [pow_succ]
    ring

/-- For every nonnegative rational slope u/v strictly below 3/2, the
base-4/3 digit sum exceeds (u/v) times the base-four scale index outside
a set of natural density zero. -/
theorem digit_sum_density_below_mean (u v : ℕ) (hu : 2*u < 3*v) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun n =>
      v * OMA.S_oeis_a244041.a n ≤ u * (Nat.log 4 n + 1)).card : ℝ) / N) atTop (nhds 0) := by
  let f := fun n : ℕ => 3*(n/4)
  let p := fun k n : ℕ => ∑ i ∈ Finset.range k, f^[i] n % 4
  let q := fun k n : ℕ => 2*(p k n : ℤ)-3*(k:ℤ)
  let K := fun N => Nat.log 4 N + 1
  let E := fun N => (Finset.range N).filter fun n => v*OMA.S_oeis_a244041.a n ≤ u*K n
  have pstep (k n : ℕ) : p (k+1) n = n%4 + p k (f n) := by
    simp only [p, Finset.sum_range_succ', Function.iterate_succ_apply, Function.iterate_zero_apply]
    exact Nat.add_comm _ _
  have ple (k n : ℕ) : p k n ≤ OMA.S_oeis_a244041.a n := by
    induction k generalizing n with
    | zero => simp [p]
    | succ k ih =>
      rw [pstep, a_step n]
      exact Nat.add_le_add_left (ih (f n)) _
  have qzero (n : ℕ) : q 0 n = 0 := by simp [q,p]
  have qstep (k n : ℕ) : q (k+1) n = (2*((n%4 : ℕ):ℤ)-3) + q k (3*(n/4)) := by
    simp only [q, pstep, Nat.cast_add, Nat.cast_succ]
    dsimp [f]
    ring
  have count (N : ℕ) :
      ((E N).card : ℤ)*(K N:ℤ)^2 ≤ (v:ℤ)^2*(5*(K N:ℤ)*4^(K N)) := by
    let k := K N
    have each (n : ℕ) (hn : n ∈ E N) : (k:ℤ)^2 ≤ (v:ℤ)^2 * (q k n)^2 := by
      obtain ⟨hb, hd⟩ := Finset.mem_filter.mp hn
      have hK : K n ≤ k := Nat.succ_le_succ (Nat.log_mono_right (Finset.mem_range.mp hb).le)
      have ht := (Nat.mul_le_mul_left v (ple k n)).trans (hd.trans (Nat.mul_le_mul_left u hK))
      have hn' : 2*(v*p k n)+k ≤ (3*v)*k := by
        calc 2*(v*p k n)+k ≤ 2*(u*k)+k := by omega
             _ = (2*u+1)*k := by ring
             _ ≤ (3*v)*k := Nat.mul_le_mul_right k hu
      have hc : (2:ℤ)*((v:ℤ)*(p k n:ℤ))+(k:ℤ) ≤ (3*v)*k := by exact_mod_cast hn'
      have hg : (k:ℤ) ≤ -((v:ℤ)*q k n) := by dsimp [q]; linarith
      have := mul_self_le_mul_self (by positivity : 0 ≤ (k:ℤ)) hg
      nlinarith only [this]
    have sub : E N ⊆ Finset.range (4^k) := by
      intro n hn
      exact Finset.mem_range.mpr ((Finset.mem_range.mp (Finset.mem_filter.mp hn).1).trans
        (Nat.lt_pow_succ_log_self (by decide : 1 < 4) N))
    have hv := (centered_moments q qzero qstep k 1 0 (by decide)).2
    simp only [one_mul,add_zero] at hv
    calc ((E N).card : ℤ)*(k:ℤ)^2 = ∑ _n ∈ E N, (k:ℤ)^2 := by simp
         _ ≤ ∑ n ∈ E N, (v:ℤ)^2*(q k n)^2 := Finset.sum_le_sum each
         _ ≤ ∑ n ∈ Finset.range (4^k), (v:ℤ)^2*(q k n)^2 :=
           Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
         _ = _ := by rw [← Finset.mul_sum, hv]
  have hk : Tendsto K atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (4^b)] with N h
    exact (Nat.le_log_of_pow_le (by decide : 1 < 4) h).trans (Nat.le_succ _)
  have hlim : Tendsto (fun N => (20:ℝ)*(v:ℝ)^2/(K N:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hlim
  filter_upwards [eventually_ge_atTop 1] with N hn
  change ((E N).card : ℝ) / N ≤ 20*(v:ℝ)^2/(K N:ℝ)
  have hcnt : ((E N).card : ℝ)*(K N:ℝ)^2 ≤ (v:ℝ)^2*(5*(K N:ℝ)*4^(K N)) := by
    exact_mod_cast count N
  have hscale : (4:ℝ)^(K N) ≤ 4*N := by
    dsimp [K]
    rw [pow_succ, mul_comm]
    gcongr
    exact_mod_cast Nat.pow_log_le_self 4 (by omega : N ≠ 0)
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hK : 0 < (K N:ℝ) := by exact_mod_cast (show 0 < K N by dsimp [K]; omega)
  rw [div_le_div_iff₀ hN hK]
  apply le_of_mul_le_mul_right _ hK
  calc ((E N).card * (K N:ℝ)) * (K N:ℝ) ≤ (v:ℝ)^2*(5*(K N:ℝ)*4^(K N)) := by nlinarith only [hcnt]
       _ ≤ (v:ℝ)^2*(5*(K N:ℝ)*(4*N)) := by gcongr
       _ = _ := by ring

theorem main : H1 → H2 → OMA.R_oeis_a244041_R1.H2 := by
  let f := fun m : ℕ => 3 * (m / 4)
  let nz := fun n : ℕ => ((Finset.range n).filter fun i => f^[i] n % 4 ≠ 0).card
  let digits := fun n : ℕ => ((Finset.range n).filter fun i => f^[i] n ≠ 0).card
  intro rank residual
  obtain ⟨c, hc, small⟩ := residual
  let C : ℝ := Real.log 4 / Real.log (4/3) + 1
  have hlog : 0 < Real.log (4/3 : ℝ) := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min c (1 / (2*C)), lt_min hc (by positivity), ?_⟩
  filter_upwards [small, eventually_ge_atTop 1] with n hsmall hn
  let k := Nat.log 4 n + 1
  change min c (1 / (2*C)) * (digits n : ℝ) ≤ (nz n : ℝ)
  by_cases h : 2 * nz n ≤ k
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (hsmall (rank k n h))
  · have hnk : n < 4^k := Nat.lt_pow_succ_log_self (by decide : 1 < 4) n
    have hlogn : Real.log n ≤ (k : ℝ) * Real.log 4 := by
      have hw : (n : ℝ) ≤ (4 : ℝ)^k := by exact_mod_cast hnk.le
      simpa only [Real.log_pow] using Real.log_le_log (by exact_mod_cast hn : (0:ℝ)<n) hw
    have hlen : (digits n : ℝ) ≤ C * k := by
      have hd := digits_le_log n
      change (digits n : ℝ) ≤ _ at hd
      have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by dsimp [k]; omega)
      have hdiv := div_le_div_of_nonneg_right hlogn hlog.le
      dsimp [C]
      calc (digits n : ℝ) ≤ Real.log n / Real.log (4/3) + 1 := hd
           _ ≤ ((k : ℝ) * Real.log 4) / Real.log (4/3) + k := by linarith
           _ = _ := by ring
    have hkn : (k : ℝ) ≤ 2 * (nz n : ℝ) := by
      exact_mod_cast (show k ≤ 2*nz n by omega)
    have hlen' : (digits n : ℝ) ≤ (2*C) * (nz n : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hkn hC.le]
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith

end OMA.R_oeis_a244041_R1_H2_R1
