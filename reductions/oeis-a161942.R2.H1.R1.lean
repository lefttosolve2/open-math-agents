import OMAReductions.R_oeis_a161942_R2

/-!
Odd square starts with square root at most 511 descend within two steps
except at root 9. The exceptional roots 9 and 4355 descend in three steps.
For a larger survivor, if its first image is nonsquare, the second divisor
sum is even and must be at least twice the original square.
-/

namespace OMA.R_oeis_a161942_R2_H1_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma
open OMA.S_oeis_a161942 (a)

private def sigmaFast (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    let ps := n.primeFactorsList
    ∏ p ∈ ps.toFinset, ∑ i ∈ range (ps.count p + 1), p ^ i

private theorem sigmaFast_eq (n : ℕ) : sigmaFast n = σ 1 n := by
  by_cases h : n = 0
  · simp [h, sigmaFast]
  · simp only [sigmaFast, if_neg h, Nat.toFinset_factors, Nat.primeFactorsList_count_eq]
    rw [sigma_one_apply, Nat.sum_divisors h]

private def strip : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => if n % 2 = 0 then strip k (n / 2) else n

private theorem strip_eq {k n : ℕ} (h : n < 2 ^ k) : strip k n = ordCompl[2] n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [strip, hn]
  | succ k ih =>
    by_cases hn : n % 2 = 0
    · have hdiv : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn
      have hh : n / 2 < 2 ^ k := by rw [pow_succ] at h; omega
      have htwo : ordCompl[2] 2 = 1 := by
        simpa only [pow_one] using (Nat.ordCompl_self_pow (k := 1) Nat.prime_two)
      rw [strip, if_pos hn, ih hh]
      calc
        ordCompl[2] (n / 2) = ordCompl[2] (2 * (n / 2)) := by
          rw [Nat.ordCompl_mul, htwo, one_mul]
        _ = ordCompl[2] n := by rw [Nat.mul_div_cancel' hdiv]
    · have hnot : ¬ 2 ∣ n := fun hd => hn (Nat.mod_eq_zero_of_dvd hd)
      simp [strip, hn, Nat.factorization_eq_zero_of_not_dvd hnot]

private def fast (n : ℕ) : ℕ :=
  let s := sigmaFast n
  strip (s.log2 + 1) s

private theorem fast_eq (n : ℕ) : fast n = a n := by
  rw [fast, strip_eq (Nat.lt_log2_self (n := sigmaFast n)), sigmaFast_eq]
  rfl

private def sigmaSquareFast (r : ℕ) : ℕ :=
  if r = 0 then 0 else
    let ps := r.primeFactorsList
    ∏ p ∈ ps.toFinset, ∑ i ∈ range (2 * ps.count p + 1), p ^ i

private theorem sigmaSquareFast_eq (r : ℕ) : sigmaSquareFast r = σ 1 (r ^ 2) := by
  by_cases hr : r = 0
  · simp [sigmaSquareFast, hr]
  simp only [sigmaSquareFast, if_neg hr, Nat.toFinset_factors, Nat.primeFactorsList_count_eq]
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hr),
    Nat.primeFactors_pow _ (by decide), Nat.factorization_pow]
  simp only [Finsupp.smul_apply, nsmul_eq_mul, mul_one]
  rfl

private def squareFirst (r : ℕ) : ℕ :=
  let s := sigmaSquareFast r
  strip (s.log2 + 1) s

private theorem squareFirst_eq (r : ℕ) : squareFirst r = a (r ^ 2) := by
  rw [squareFirst, strip_eq (Nat.lt_log2_self (n := sigmaSquareFast r)), sigmaSquareFast_eq]
  rfl

private def checkedAt (j : ℕ) : Bool :=
  let r := 2 * j + 3
  let m := r ^ 2
  decide (r = 9) || decide (fast (squareFirst r) < m)

private def block (j : ℕ) : Bool := (List.range' (64 * j) 64).all checkedAt

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem block_true (j : ℕ) (hj : j < 4) : block j = true := by
  interval_cases j <;> decide +kernel

private theorem exceptional9 : fast (fast (squareFirst 9)) < 9 ^ 2 := by decide +kernel
private def knownSigma (ps : List ℕ) : ℕ :=
  ∏ p ∈ ps.toFinset, ∑ i ∈ range (ps.count p + 1), p ^ i

private theorem fast_known {n : ℕ} {ps : List ℕ} (hn : n ≠ 0) (hprod : ps.prod = n)
    (hp : ∀ p ∈ ps, p.Prime) : fast n = strip ((knownSigma ps).log2 + 1) (knownSigma ps) := by
  have hperm := Nat.primeFactorsList_unique hprod hp
  have hset : ps.toFinset = n.primeFactorsList.toFinset := by
    ext p
    simpa only [List.mem_toFinset] using (hperm.mem_iff : p ∈ ps ↔ p ∈ n.primeFactorsList)
  have hs : sigmaFast n = knownSigma ps := by
    simp only [sigmaFast, if_neg hn, knownSigma]
    apply Finset.prod_congr hset.symm
    intro p _
    rw [List.perm_iff_count.mp hperm p]
  rw [fast, hs]

set_option maxRecDepth 4096 in
private theorem exceptional4355 : fast (fast (squareFirst 4355)) < 4355 ^ 2 := by
  have h₁ : fast (4355 ^ 2) = 25851861 := by
    rw [fast_known (ps := [5, 5, 13, 13, 67, 67]) (by decide) (by decide)]
    · decide +kernel
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h₂ : fast 25851861 = 22810203 := by
    rw [fast_known (ps := [3, 3, 7, 7, 31, 31, 61]) (by decide) (by decide)]
    · decide +kernel
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h₃ : fast 22810203 = 37765 := by
    rw [fast_known (ps := [3, 3, 13, 19, 31, 331]) (by decide) (by decide)]
    · decide +kernel
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  rw [squareFirst_eq, ← fast_eq, h₁, h₂, h₃]
  decide

private theorem small_descends {m : ℕ} (hm : 1 < m) (ho : Odd m) (hs : IsSquare m)
    (hu : m ≤ 511 ^ 2) : ∃ k, a^[k] m < m := by
  obtain ⟨r, hr⟩ := hs
  have hr' : m = r ^ 2 := by simpa only [pow_two] using hr
  have hor : Odd r := by
    rw [hr', pow_two, Nat.odd_mul] at ho
    exact ho.1
  obtain ⟨i, hi⟩ := hor
  have hl : 3 ≤ r := by
    by_contra h
    have : r = 1 := by omega
    simp_all
  have hru : r ≤ 511 := by
    by_contra h
    have hlt := Nat.pow_lt_pow_left (by omega : 511 < r) (by decide : 2 ≠ 0)
    omega
  let j := (r - 3) / 2
  have hj : r = 2 * j + 3 := by dsimp [j]; omega
  have hmem : j ∈ List.range' (64 * (j / 64)) 64 := List.mem_range'_1.mpr (by omega)
  have h := List.all_eq_true.mp (block_true (j / 64) (by omega)) j hmem
  simp only [checkedAt, ← hj, squareFirst_eq, ← hr', fast_eq, Bool.or_eq_true,
    decide_eq_true_eq] at h
  rcases h with h | h
  · refine ⟨3, ?_⟩
    rw [hr', h]
    change a (a (a (9 ^ 2))) < 9 ^ 2
    simpa only [fast_eq, squareFirst_eq] using exceptional9
  · exact ⟨2, h⟩

private theorem square_of_odd_sigma {n : ℕ} (ho : Odd n) (hσ : Odd (σ 1 n)) : IsSquare n := by
  have hn : n ≠ 0 := by obtain ⟨j, hj⟩ := ho; omega
  have he (p : ℕ) : Even (n.factorization p) := by
    by_cases hp : p ∈ n.primeFactors
    · let g (q : ℕ) := ∑ i ∈ range (n.factorization q + 1), q ^ i
      have hd : g p ∣ σ 1 n := by
        rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
        simpa only [g, mul_one] using dvd_prod_of_mem g hp
      have hop : Odd p := by
        apply Nat.not_even_iff_odd.mp
        intro h
        exact Nat.not_even_iff_odd.mpr ho
          (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp h).trans (Nat.dvd_of_mem_primeFactors hp)))
      have hg : Odd (g p) := by
        apply Nat.not_even_iff_odd.mp
        intro h
        exact Nat.not_even_iff_odd.mpr hσ (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp h).trans hd))
      change Odd (∑ i ∈ range (n.factorization p + 1), p ^ i) at hg
      have hfilter : ((range (n.factorization p + 1)).filter fun i => Odd (p ^ i)) =
          range (n.factorization p + 1) := filter_eq_self.mpr (fun i _ => hop.pow)
      rw [Finset.odd_sum_iff_odd_card_odd, hfilter, Finset.card_range, Nat.odd_iff] at hg
      rw [Nat.even_iff]
      omega
    · have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
        rwa [Nat.support_factorization])
      simp [hz]
  let f := n.factorization.mapRange (fun e => e / 2) rfl
  have hf : f ≤ n.factorization := fun p => Nat.div_le_self _ _
  let r := f.prod (· ^ ·)
  have hr : r ≠ 0 := by
    intro h
    have hd : r ∣ n := Nat.prod_pow_dvd_of_le_factorization hf
    simp [h, hn] at hd
  refine ⟨r, ?_⟩
  rw [← pow_two]
  apply Nat.eq_of_factorization_eq hn (pow_ne_zero _ hr)
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
  change n.factorization p = 2 * (f.prod (· ^ ·)).factorization p
  rw [Nat.factorization_prod_pow_eq_self_of_le_factorization hf]
  change n.factorization p = 2 * (n.factorization p / 2)
  obtain ⟨e, hh⟩ := he p
  omega

private theorem iterate_three_eq (r : ℕ) :
    a^[3] (r ^ 2) = fast (fast (squareFirst r)) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, fast_eq, squareFirst_eq]

/-- Larger survivors whose first image is another odd square. -/
def H1 : Prop := ∀ m : ℕ, 511 ^ 2 < m → m ≠ 4355 ^ 2 → Odd m → IsSquare m →
  IsSquare (a m) → m ≤ a m → m ≤ a (a m) → ∃ k, a^[k] m < m

/-- Larger nonsquare first images with a divisor sum at least twice the start. -/
def H2 : Prop := ∀ m : ℕ, 511 ^ 2 < m → m ≠ 4355 ^ 2 → Odd m → IsSquare m →
  ¬ IsSquare (a m) → m ≤ a m → m ≤ a (a m) → 2 * m ≤ σ 1 (a m) → ∃ k, a^[k] m < m

theorem main : H1 → H2 → OMA.R_oeis_a161942_R2.H1 := by
  intro squares nonsquares m hm ho hs hfirst hsecond
  by_cases hb : m ≤ 511 ^ 2
  · exact small_descends hm ho hs hb
  by_cases hexc : m = 4355 ^ 2
  · refine ⟨3, Eq.mpr (congrArg (fun x => a^[3] x < x) hexc) ?_⟩
    exact Eq.mpr (congrArg (fun x => x < 4355 ^ 2) (iterate_three_eq 4355)) exceptional4355
  by_cases hi : IsSquare (a m)
  · exact squares m (by omega) hexc ho hs hi hfirst hsecond
  have hoi := OMA.R_oeis_a161942_R2.a_odd m (by omega)
  have hv : Even (σ 1 (a m)) := Nat.not_odd_iff_even.mp (fun h => hi (square_of_odd_sigma hoi h))
  have hp : 0 < σ 1 (a m) := sigma_pos 1 _ (by omega)
  have he := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hp.ne' (even_iff_two_dvd.mp hv)
  have h2 : 2 ≤ 2 ^ (σ 1 (a m)).factorization 2 := by
    calc
      2 = 2 ^ (1 : ℕ) := by decide
      _ ≤ _ := pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) he
  have hid := Nat.ordProj_mul_ordCompl_eq_self (σ 1 (a m)) 2
  change 2 ^ (σ 1 (a m)).factorization 2 * a (a m) = σ 1 (a m) at hid
  apply nonsquares m (by omega) hexc ho hs hi hfirst hsecond
  rw [← hid]
  exact Nat.mul_le_mul h2 hsecond

end OMA.R_oeis_a161942_R2_H1_R1
