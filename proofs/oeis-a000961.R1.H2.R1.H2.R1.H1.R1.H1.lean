import OMAReductions.R_oeis_a000961_R1_H2_R1_H2_R1_H1_R1

/-!
# A finite upper bound for reciprocal primes in a congruence class

For s = 81/80, filter two sums over the odd numbers by the primes of the set.
In the signed sum a removed prime changes the sign, because it is 2 mod 3.
Together the two sieves bound the square of the product of 1+p^(-s).
A factorial supplies the logarithmic error budget for changing s back to 1.
The remaining logarithm error telescopes across disjoint gaps between odd primes.

This proves only the reciprocal-mass step for the A000961 reduction.
-/

namespace Reciprocal961

noncomputable def w (k : ℕ) : ℝ := (k : ℝ) ^ (-(81/80 : ℝ))

def chi (k : ℕ) : ℝ := if k % 3 = 1 then 1 else if k % 3 = 2 then -1 else 0

private noncomputable def oddPrefix (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ => k % 2 = 1), f k

private theorem oddPrefix_succ (f : ℕ → ℝ) (n : ℕ) :
    oddPrefix f (n+1) = oddPrefix f n + if (n+1) % 2 = 1 then f (n+1) else 0 := by
  simp only [oddPrefix, Finset.sum_filter, Finset.sum_Icc_succ_top (show 1 ≤ n+1 by omega)]

private theorem oddPrefix_one (f : ℕ → ℝ) : oddPrefix f 1 = f 1 := by
  norm_num [oddPrefix, Finset.sum_filter]

-- A two-unit step gives a telescoping majorant for the odd terms.
private theorem power_gap (x y : ℝ) (hx : 0 < x) (hxy : y = x + 2) :
    y ^ (-(81/80 : ℝ)) + 40 * y ^ (-(1/80 : ℝ)) ≤ 40 * x ^ (-(1/80 : ℝ)) := by
  have hy : 0 < y := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have hr : x / y - 1 = -2 / y := by
    rw [← div_self hy.ne', ← sub_div, show x - y = -2 by linarith]
  rw [Real.log_div hx.ne' hy.ne', hr] at hlog
  have h : (-2 / y) * (-(1/80 : ℝ)) + 1 ≤
      Real.exp ((Real.log x - Real.log y) * (-(1/80 : ℝ))) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [hlog]
  have hmul := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hy.le (-(1/80 : ℝ)))
  have hs : y ^ (-(1/80 : ℝ)) * Real.exp ((Real.log x - Real.log y) * (-(1/80 : ℝ))) =
      x ^ (-(1/80 : ℝ)) := by
    rw [Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hx, ← Real.exp_add]
    congr 1
    ring
  rw [hs] at hmul
  rw [show -(81/80 : ℝ) = -(1/80 : ℝ) - 1 by norm_num, Real.rpow_sub_one hy.ne']
  calc
    _ = 40 * (y ^ (-(1/80 : ℝ)) * ((-2 / y) * (-(1/80 : ℝ)) + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by norm_num)

private theorem prefix_upper (n : ℕ) (hn : 1 ≤ n) :
    oddPrefix w n +
      40 * ((if n % 2 = 1 then n else n-1 : ℕ) : ℝ) ^ (-(1/80 : ℝ)) ≤ 41 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [oddPrefix_one, w, Real.one_rpow]
  | succ n hn ih =>
    rw [oddPrefix_succ]
    by_cases h : (n+1) % 2 = 1
    · have h' : n % 2 ≠ 1 := by omega
      simp only [if_neg h'] at ih
      simp only [if_pos h]
      have hgap : w (n+1) + 40 * ((n+1 : ℕ) : ℝ) ^ (-(1/80 : ℝ)) ≤
          40 * ((n-1 : ℕ) : ℝ) ^ (-(1/80 : ℝ)) := by
        exact power_gap ((n-1 : ℕ) : ℝ) ((n+1 : ℕ) : ℝ)
          (by exact_mod_cast (show 0 < n-1 by omega))
          (by exact_mod_cast (show n+1 = n-1+2 by omega))
      linarith only [ih, hgap]
    · have h' : n % 2 = 1 := by omega
      simpa only [if_neg h, if_pos h', add_zero, Nat.add_sub_cancel] using ih

theorem initialU (n : ℕ) :
    (∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ => k % 2 = 1), w k) ≤ 83/2 := by
  change oddPrefix w n ≤ 83/2
  by_cases hn : 1 ≤ n
  · have hp := Real.rpow_nonneg
      (Nat.cast_nonneg (α := ℝ) (if n % 2 = 1 then n else n-1)) (-(1/80 : ℝ))
    linarith only [prefix_upper n hn, hp]
  · have he : n = 0 := by omega
    rw [he]
    norm_num [oddPrefix]

-- A term at 6j+1 covers the next negative contribution, at 6j+5.
private noncomputable def reserve (n : ℕ) : ℝ :=
  if n % 6 = 0 ∨ n % 6 = 5 then 0 else w (n + 5 - n % 6)

private theorem reserve_step (n : ℕ) :
    reserve (n+1) ≤ reserve n +
      if (n+1) % 2 = 1 then w (n+1) * chi (n+1) else 0 := by
  by_cases h0 : n % 6 = 0
  · have h6 : (n+1) % 6 = 1 := by omega
    have h2 : (n+1) % 2 = 1 := by omega
    have h3 : (n+1) % 3 = 1 := by omega
    have hle : w (n+1+5-1) ≤ w (n+1) := by
      exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega))
        (Nat.cast_le.mpr (by omega)) (by norm_num)
    simpa [reserve, chi, h0, h6, h2, h3] using hle
  by_cases h4 : n % 6 = 4
  · have h6 : (n+1) % 6 = 5 := by omega
    have h2 : (n+1) % 2 = 1 := by omega
    have h3 : (n+1) % 3 = 2 := by omega
    have he : n+5-4 = n+1 := by omega
    simp [reserve, chi, h4, h6, h2, h3, he]
  by_cases h5 : n % 6 = 5
  · have h6 : (n+1) % 6 = 0 := by omega
    have h2 : (n+1) % 2 ≠ 1 := by omega
    simp [reserve, h5, h6, h2]
  have ha : ¬ ((n+1) % 6 = 0 ∨ (n+1) % 6 = 5) := by omega
  have hb : ¬ (n % 6 = 0 ∨ n % 6 = 5) := by omega
  have he : n+1+5-(n+1)%6 = n+5-n%6 := by omega
  have hz : (if (n+1) % 2 = 1 then w (n+1) * chi (n+1) else 0) = 0 := by
    split
    · have h3 : (n+1) % 3 = 0 := by omega
      simp [chi, h3]
    · rfl
  simp only [reserve, if_neg ha, if_neg hb, he, hz, add_zero, le_refl]

private theorem prefix_lower (n : ℕ) (hn : 1 ≤ n) :
    4/5 + reserve n ≤ oddPrefix (fun k => w k * chi k) n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h5 : (5 : ℝ) ^ (-(81/80 : ℝ)) ≤ 1/5 := by
      have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 5 by norm_num)
        (show -(81/80 : ℝ) ≤ -1 by norm_num)
      simpa only [Real.rpow_neg_one, one_div] using h
    have hw : w 5 ≤ 1/5 := by simpa [w] using h5
    rw [oddPrefix_one]
    have hr : reserve 1 = w 5 := by norm_num [reserve]
    have hw1 : w 1 = 1 := by simp [w]
    rw [hr, hw1, show chi 1 = 1 by norm_num [chi]]
    linarith only [hw]
  | succ n hn ih =>
    rw [oddPrefix_succ]
    linarith only [ih, reserve_step n]

theorem initialL (n : ℕ) (hn : 1 ≤ n) :
    (4/5:ℝ) ≤ ∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ => k % 2 = 1), w k * chi k := by
  have h : 0 ≤ reserve n := by
    unfold reserve
    split
    · exact le_rfl
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact le_trans (le_add_of_nonneg_right h) (prefix_lower n hn)

end Reciprocal961

namespace Reciprocal961

open Finset

/- Removing a prime congruent to 2 modulo 3 increases the signed sum and
decreases the unsigned sum. Using exact multiples of all the primes as
cutoffs gives both estimates with finite sums. -/

private def sift (T : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun k : ℕ => k % 2 = 1 ∧ ∀ q ∈ T, ¬ q ∣ k)

private noncomputable def U (T : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ sift T n, w k

private noncomputable def L (T : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ sift T n, w k * chi k

private lemma sift_insert {T : Finset ℕ} {n p k : ℕ} :
    k ∈ sift (insert p T) n ↔ k ∈ sift T n ∧ ¬ p ∣ k := by
  simp only [sift, mem_filter, Finset.forall_mem_insert]
  exact ⟨fun ⟨hi, ho, hp, ht⟩ => ⟨⟨hi, ho, ht⟩, hp⟩,
    fun ⟨⟨hi, ho, ht⟩, hp⟩ => ⟨hi, ho, hp, ht⟩⟩

private lemma sift_mul {T : Finset ℕ} {p : ℕ} (ht : ∀ q ∈ T, q.Prime)
    (hp : p.Prime) (ho : p % 2 = 1) (hout : p ∉ T) (n k : ℕ) :
    p * k ∈ sift T (p * n) ↔ k ∈ sift T n := by
  have parity : p * k % 2 = k % 2 := by rw [Nat.mul_mod, ho, one_mul, Nat.mod_mod]
  simp only [sift, mem_filter, mem_Icc, parity]
  constructor
  · rintro ⟨⟨hpos, hle⟩, hodd, hdiv⟩
    have hk : 1 ≤ k := by
      by_cases hz : k = 0
      · simp [hz] at hpos
      · omega
    exact ⟨⟨hk, Nat.le_of_mul_le_mul_left hle hp.pos⟩, hodd,
      fun q hq h => hdiv q hq (dvd_mul_of_dvd_right h p)⟩
  · rintro ⟨⟨hpos, hle⟩, hodd, hdiv⟩
    refine ⟨⟨Nat.mul_pos hp.pos hpos, Nat.mul_le_mul_left p hle⟩, hodd, ?_⟩
    intro q hq h
    rcases (ht q hq).dvd_mul.mp h with hd | hd
    · have heq := (Nat.prime_dvd_prime_iff_eq (ht q hq) hp).mp hd
      exact hout (heq ▸ hq)
    · exact hdiv q hq hd

private lemma sieve_split {T : Finset ℕ} {p : ℕ} (ht : ∀ q ∈ T, q.Prime)
    (hp : p.Prime) (ho : p % 2 = 1) (hout : p ∉ T) (n : ℕ)
    (f : ℕ → ℝ) (z : ℝ) (hf : ∀ k, f (p*k) = z * f k) :
    (∑ k ∈ sift T (p*n), f k) =
      (∑ k ∈ sift (insert p T) (p*n), f k) + z * ∑ k ∈ sift T n, f k := by
  have rest : (sift T (p*n)).filter (fun k => ¬ p ∣ k) = sift (insert p T) (p*n) := by
    ext k
    rw [mem_filter, sift_insert]
  have removed : z * ∑ k ∈ sift T n, f k =
      ∑ k ∈ sift T (p*n) with p ∣ k, f k := by
    rw [Finset.mul_sum]
    refine sum_bij (fun k _ => p*k) ?_ ?_ ?_ ?_
    · intro k hk
      exact mem_filter.mpr ⟨(sift_mul ht hp ho hout n k).mpr hk, k, rfl⟩
    · intro a _ b _ hab
      exact mul_left_cancel₀ hp.ne_zero hab
    · intro b hb
      obtain ⟨hb', k, rfl⟩ := mem_filter.mp hb
      exact ⟨k, (sift_mul ht hp ho hout n k).mp hb', rfl⟩
    · intro k _
      exact (hf k).symm
  rw [removed, ← rest, add_comm]
  exact (sum_filter_add_sum_filter_not (sift T (p*n)) (fun k => p ∣ k) f).symm

private lemma w_mul (p k : ℕ) : w (p*k) = w p * w k := by
  unfold w
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

private lemma w_ge_zero (k : ℕ) : 0 ≤ w k :=
  Real.rpow_nonneg (Nat.cast_nonneg k) _

private lemma chi_mul {p : ℕ} (hm : p % 3 = 2) (k : ℕ) : chi (p*k) = -chi k := by
  unfold chi
  rw [Nat.mul_mod p k 3, hm]
  rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h | h | h <;> norm_num [h]

private lemma unsigned_ge_signed (T : Finset ℕ) (n : ℕ) : L T n ≤ U T n := by
  unfold L U
  refine sum_le_sum fun k _ => mul_le_of_le_one_right (w_ge_zero k) ?_
  unfold chi
  split_ifs <;> norm_num

private lemma unsigned_step {T : Finset ℕ} {p : ℕ} (ht : ∀ q ∈ T, q.Prime)
    (hp : p.Prime) (ho : p % 2 = 1) (hout : p ∉ T) (n : ℕ) :
    (1 + w p) * U (insert p T) n ≤ U T (p*n) := by
  have h₁ : U (insert p T) n ≤ U (insert p T) (p*n) := by
    unfold U
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => w_ge_zero k)
    have hn : n ≤ p*n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ p from hp.pos)
    intro k hk
    obtain ⟨hi, hv⟩ := mem_filter.mp hk
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hu.trans hn⟩, hv⟩
  have h₂ : U (insert p T) n ≤ U T n :=
    sum_le_sum_of_subset_of_nonneg (fun _ hk => (sift_insert.mp hk).1) (fun k _ _ => w_ge_zero k)
  have he : U T (p*n) = U (insert p T) (p*n) + w p * U T n :=
    sieve_split ht hp ho hout n w (w p) (w_mul p)
  rw [he, add_mul, one_mul]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (w_ge_zero p))

private lemma signed_step {T : Finset ℕ} {p : ℕ} (ht : ∀ q ∈ T, q.Prime)
    (hp : p.Prime) (ho : p % 2 = 1) (hm : p % 3 = 2) (hout : p ∉ T) (n : ℕ) :
    L (insert p T) (p*n) = L T (p*n) + w p * L T n := by
  have he : L T (p*n) = L (insert p T) (p*n) + (-w p) * L T n := by
    refine sieve_split ht hp ho hout n (fun k => w k * chi k) (-w p) ?_
    intro k
    rw [w_mul, chi_mul hm]
    ring
  rw [he, neg_mul]
  ring

private lemma unsigned_bound (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime)
    (hl : ∀ p ∈ T, 5 ≤ p) (n : ℕ) :
    (∏ p ∈ T, (1 + w p)) * U T n ≤ 83/2 := by
  induction T using Finset.induction_on generalizing n with
  | empty =>
    simpa [U, sift] using initialU n
  | @insert p T hout ih =>
    have ht : ∀ q ∈ T, q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
    have hlt : ∀ q ∈ T, 5 ≤ q := fun q hq => hl q (mem_insert_of_mem hq)
    have hpr := hp p (mem_insert_self _ _)
    have hge := hl p (mem_insert_self _ _)
    have ho := hpr.mod_two_eq_one_iff_ne_two.mpr (by omega)
    have hprod : 0 ≤ ∏ q ∈ T, (1 + w q) :=
      prod_nonneg fun q _ => add_nonneg zero_le_one (w_ge_zero q)
    rw [prod_insert hout, mul_comm (1 + w p), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (unsigned_step ht hpr ho hout n) hprod).trans
      (ih ht hlt (p*n))

private lemma signed_bound (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime)
    (hl : ∀ p ∈ T, 5 ≤ p) (hm : ∀ p ∈ T, p % 3 = 2) (n : ℕ) (hn : 1 ≤ n) :
    (∏ p ∈ T, (1 + w p)) * (4/5) ≤ L T ((∏ p ∈ T, p) * n) := by
  induction T using Finset.induction_on generalizing n with
  | empty =>
    simpa [L, sift] using initialL n hn
  | @insert p T hout ih =>
    have ht : ∀ q ∈ T, q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
    have hlt : ∀ q ∈ T, 5 ≤ q := fun q hq => hl q (mem_insert_of_mem hq)
    have hmt : ∀ q ∈ T, q % 3 = 2 := fun q hq => hm q (mem_insert_of_mem hq)
    have hpr := hp p (mem_insert_self _ _)
    have hge := hl p (mem_insert_self _ _)
    have ho := hpr.mod_two_eq_one_iff_ne_two.mpr (by omega)
    have hpn : 1 ≤ p*n := Nat.mul_pos hpr.pos hn
    have ha := ih ht hlt hmt (p*n) hpn
    have hb := ih ht hlt hmt n hn
    rw [prod_insert hout, prod_insert hout, Nat.mul_assoc,
      signed_step ht hpr ho (hm p (mem_insert_self _ _)) hout, mul_assoc, add_mul, one_mul]
    rw [← Nat.mul_assoc, Nat.mul_comm _ p, Nat.mul_assoc] at ha
    exact add_le_add ha (mul_le_mul_of_nonneg_left hb (w_ge_zero p))

theorem sieve (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) (hl : ∀ p ∈ s, 5 ≤ p)
    (hm : ∀ p ∈ s, p % 3 = 2) :
    (∏ p ∈ s, (1 + (p : ℝ) ^ (-(81/80 : ℝ)))) ^ 2 ≤ 52 := by
  let P := ∏ p ∈ s, (1 + w p)
  have hP : 0 ≤ P := prod_nonneg fun p _ => add_nonneg zero_le_one (w_ge_zero p)
  have hL : P * (4/5) ≤ U s ((∏ p ∈ s, p) * 1) :=
    (signed_bound s hp hl hm 1 le_rfl).trans (unsigned_ge_signed _ _)
  have hb : P * (P * (4/5)) ≤ 83/2 :=
    (mul_le_mul_of_nonneg_left hL hP).trans (unsigned_bound s hp hl _)
  change P ^ 2 ≤ 52
  linarith only [hb]

end Reciprocal961

namespace Reciprocal961

private theorem logFactorialBound (s : Finset ℕ) (n : ℕ) :
    (∑ p ∈ s, (n.factorial.factorization p : ℝ) * Real.log p) ≤
      (n : ℝ) * Real.log n := by
  calc
    _ ≤ ∑ p ∈ s ∪ n.factorial.factorization.support,
          (n.factorial.factorization p : ℝ) * Real.log p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      exact fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
    _ = Real.log (n.factorial : ℝ) := by
      rw [Real.log_nat_eq_sum_factorization n.factorial, Finsupp.sum]
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro p _ hp
      rw [Finsupp.notMem_support_iff.mp hp, Nat.cast_zero, zero_mul]
    _ ≤ Real.log ((n : ℝ) ^ n) :=
      Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
        (by exact_mod_cast Nat.factorial_le_pow n)
    _ = _ := Real.log_pow _ _

private theorem logPrimeBound {n p : ℕ} (hn : Real.exp 1 ≤ (n : ℝ)) (hp : p.Prime) :
    (n : ℝ) * (Real.log p / (p : ℝ)) ≤
      (n.factorial.factorization p : ℝ) * Real.log p + Real.log n := by
  by_cases h : p ≤ n
  · have hfac : n / p ≤ n.factorial.factorization p := by
      have hle := Nat.factorization_le_factorization_of_dvd_right (a := p)
        (Nat.factorial_dvd_factorial (Nat.mul_div_le n p))
        (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
      rw [Nat.factorization_factorial_mul hp] at hle
      exact (Nat.le_add_left _ _).trans hle
    have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have hdiv : (n : ℝ) / p ≤ (n.factorial.factorization p : ℝ) + 1 := by
      apply (div_le_iff₀ hpos).mpr
      have hnat : n < (n.factorial.factorization p + 1) * p :=
        (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_of_le hfac)
      exact_mod_cast hnat.le
    calc
      _ = ((n : ℝ) / p) * Real.log p := by rw [← mul_div_assoc, div_mul_eq_mul_div]
      _ ≤ ((n.factorial.factorization p : ℝ) + 1) * Real.log p :=
        mul_le_mul_of_nonneg_right hdiv (Real.log_natCast_nonneg p)
      _ ≤ _ := by
        rw [add_mul, one_mul]
        exact add_le_add le_rfl (Real.log_le_log hpos (by exact_mod_cast h))
  · have hnpos := (Real.exp_pos 1).trans_le hn
    have hnp : (n : ℝ) ≤ p := by exact_mod_cast (le_of_not_ge h)
    have hlog : Real.log p / (p : ℝ) ≤ Real.log n / (n : ℝ) :=
      Real.log_div_self_antitoneOn (Set.mem_Ici.mpr hn)
        (Set.mem_Ici.mpr (hn.trans hnp)) hnp
    calc
      _ ≤ (n : ℝ) * (Real.log n / (n : ℝ)) := mul_le_mul_of_nonneg_left hlog hnpos.le
      _ = Real.log n := mul_div_cancel₀ _ hnpos.ne'
      _ ≤ _ := le_add_of_nonneg_left
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))

private theorem logBudgetAux (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime)
    (n : ℕ) (hn : Real.exp 1 ≤ (n : ℝ)) :
    (n : ℝ) * (∑ p ∈ s, Real.log p / (p : ℝ)) ≤
      ((n : ℝ) + s.card) * Real.log n := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ s, ((n.factorial.factorization p : ℝ) * Real.log p + Real.log n) :=
      Finset.sum_le_sum fun p h => logPrimeBound hn (hp p h)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_mul]
      exact add_le_add (logFactorialBound s n) le_rfl

theorem logBudget (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime)
    (hs : s.card ≤ 100000000000000) :
    (∑ p ∈ s, Real.log p / (p : ℝ)) ≤ 38 := by
  let n : ℕ := 2 ^ 52
  have hn : Real.exp 1 ≤ (n : ℝ) := Real.exp_one_lt_three.le.trans (by norm_num [n])
  have hlog : Real.log (n : ℝ) ≤ 52 * 0.6931471808 := by
    simp only [n, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by norm_num)
  have hcard : (s.card : ℝ) ≤ 100000000000000 := by exact_mod_cast hs
  apply (mul_le_mul_iff_right₀ ((Real.exp_pos 1).trans_le hn)).mp
  calc
    _ ≤ ((n : ℝ) + s.card) * Real.log n := logBudgetAux s hp n hn
    _ ≤ ((n : ℝ) + 100000000000000) * (52 * 0.6931471808) :=
      mul_le_mul (add_le_add le_rfl hcard) hlog (Real.log_natCast_nonneg n)
        (add_nonneg (Nat.cast_nonneg _) (by norm_num))
    _ ≤ _ := by norm_num [n]

end Reciprocal961

namespace Reciprocal961

open Finset

/-- The gap intervals [p-1,p+1] for distinct odd primes have disjoint interiors. -/
private theorem gaps (s : Finset ℕ) (k : ℕ) (hk : 2 ≤ k)
    (low : ∀ p ∈ s, k ≤ p) (odd : ∀ p ∈ s, p % 2 = 1) :
    (∑ p ∈ s, (1 / ((p : ℝ)-1) - 1 / ((p : ℝ)+1))) ≤ 1 / ((k : ℝ)-1) := by
  induction s using Finset.induction_on_min generalizing k with
  | empty =>
    rw [sum_empty]
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    exact div_nonneg zero_le_one (by linarith)
  | insert p s hmin ih =>
    have hkp := low p (mem_insert_self _ _)
    have hp := odd p (mem_insert_self _ _)
    have hs (q : ℕ) (hq : q ∈ s) : q % 2 = 1 := odd q (mem_insert_of_mem hq)
    have tail := ih (p+2) (by omega) (fun q hq => by
      have := hs q hq
      have := hmin q hq
      omega) hs
    have H : ((p+2 : ℕ) : ℝ)-1 = (p : ℝ)+1 := by push_cast; ring
    rw [H] at tail
    rw [sum_insert (show p ∉ s from fun h => (hmin _ h).false)]
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
    refine le_trans (b := 1 / ((p : ℝ)-1)) (by linarith) ?_
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- A tangent bound for the logarithm plus the gap budget. -/
private lemma logCost (x a : ℝ) (hx : 1 < x) (ha : 0 ≤ a) (hu : a ≤ 1/x) :
    a ≤ Real.log (1+a) + (1/(x-1)-1/(x+1))/2 := by
  have pos : 0 < x := by linarith
  have cost := Real.one_sub_inv_le_log_of_pos (show 0 < 1+a by positivity)
  have f : a/(1+a) ≤ 1/(x+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := (le_div_iff₀ pos).mp hu
    nlinarith
  have g : a * (a/(1+a)) ≤ (1/x) * (1/(x+1)) :=
    mul_le_mul hu f (by positivity) (by positivity)
  have e : a = 1 - (1+a)⁻¹ + a * (a/(1+a)) := by
    have : 0 < 1+a := by positivity
    field_simp
    ring
  have b : (1/x) * (1/(x+1)) ≤ (1/(x-1)-1/(x+1))/2 := by
    have : 0 < x - 1 := by linarith
    field_simp
    nlinarith
  linarith

private theorem scale (x : ℝ) (hx : 1 < x) :
    1/x ≤ x ^ (-(81/80 : ℝ)) + Real.log x / x / 80 := by
  have hp : 0 < x := by linarith
  have e : x ^ (-(81/80 : ℝ)) * x = Real.exp (-(Real.log x / 80)) := by
    rw [← Real.rpow_add_one (ne_of_gt hp), Real.rpow_def_of_pos hp]
    congr 1
    ring
  have h := Real.add_one_le_exp (-(Real.log x / 80))
  rw [← e] at h
  field_simp
  linarith

private theorem sum_bound (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime)
    (hl : ∀ p ∈ s, 5 ≤ p) (hm : ∀ p ∈ s, p % 3 = 2)
    (hs : s.card ≤ 100000000000000) :
    (∑ p ∈ s, 1 / (p : ℝ)) ≤ 2 + 1/8 + 38/80 := by
  have odd (p : ℕ) (h : p ∈ s) := (hp p h).mod_two_eq_one_iff_ne_two.mpr
    (by have := hl p h; omega)
  have logTerm : (∑ p ∈ s, Real.log (1 + w p)) ≤ 2 := by
    have prodPos : 0 < ∏ p ∈ s, (1 + w p) :=
      prod_pos (fun p h => by unfold w; positivity)
    have h := Real.log_le_log (pow_pos prodPos 2) (sieve s hp hl hm)
    rw [Real.log_pow, Real.log_prod (fun p _ => by unfold w; positivity)] at h
    have h52 : Real.log 52 ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have eh : (27/10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have m := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10) eh 4
      rw [← Real.exp_nat_mul] at m
      norm_num at m
      linarith
    norm_num only [Nat.cast_ofNat] at h
    linarith
  have gap := gaps s 5 (by decide) hl odd
  norm_num at gap
  have bud := logBudget s hp hs
  have bound : (∑ p ∈ s, 1 / (p : ℝ)) ≤
      ∑ p ∈ s, (Real.log (1 + w p) +
        (1/((p : ℝ)-1)-1/((p : ℝ)+1))/2 + Real.log p / p / 80) := by
    apply sum_le_sum
    intro p h
    have pe : (1:ℝ) < p := by exact_mod_cast (show 1 < p by have := hl p h; omega)
    have uw : w p ≤ 1/(p:ℝ) := by
      unfold w
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le pe.le (by norm_num)
    exact (scale p pe).trans (add_le_add_left (logCost p (w p) pe
      (by unfold w; positivity) uw) _)
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, sum_sub_distrib] at bound
  simp only [one_div] at bound ⊢
  linarith

end Reciprocal961

open Finset Reciprocal961 in
theorem OMA.solution : OMA.R_oeis_a000961_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro s hp h2 hm hs
  let t := s.erase 3
  have tp (p : ℕ) (h : p ∈ t) := hp p (mem_of_mem_erase h)
  have tm (p : ℕ) (h : p ∈ t) : p % 3 = 2 :=
    (hm p (mem_of_mem_erase h)).resolve_left (mem_erase.mp h).1
  have tl (p : ℕ) (h : p ∈ t) : 5 ≤ p := by
    have := (tp p h).two_le
    have np : p ≠ 2 := fun e => h2 (e ▸ mem_of_mem_erase h)
    have := tm p h
    omega
  have b := sum_bound t tp tl tm ((card_le_card (erase_subset _ _)).trans hs)
  have e : (∑ p ∈ s, 1 / (p : ℝ)) ≤ 1/3 + ∑ p ∈ t, 1 / (p : ℝ) := by
    dsimp [t]
    by_cases h : 3 ∈ s
    · simpa using (add_sum_erase s (fun p : ℕ => 1 / (p : ℝ)) h).symm.le
    · rw [erase_eq_of_notMem h]
      linarith
  have result : (∑ p ∈ s, 1 / (p : ℝ)) < 2945/1000 := by linarith
  rw [show (2.945 : ℚ) = 2945 / 1000 by norm_num, ← Rat.cast_lt (K := ℝ)]
  push_cast
  exact result
