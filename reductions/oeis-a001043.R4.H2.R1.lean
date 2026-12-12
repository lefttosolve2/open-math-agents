import OMAReductions.R_oeis_a001043_R4

/-!
The first 32 prime-block reciprocals sum to less than one for every block length at
least two. For a target above one, the greedy prefix therefore ends at a block
whose first prime is at least 65. An expansion of the remaining fraction uses
only denominators larger than those in the prefix.

The divergence and prefix argument follows Zhi-Wei Sun's MathOverflow question
503426 and the formalization of the odd case in A001043.R1.H2.R2.
-/

namespace OMA.R_oeis_a001043_R4_H2_R1

open Finset OMA.S_oeis_a001043

private theorem block_strictMono {m : ℕ} (hm : 0 < m) : StrictMono (primeBlockSum m) := by
  let hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  intro a b hab
  unfold primeBlockSum
  apply sum_lt_sum
  · intro i _
    exact hmono.monotone (Nat.add_le_add_right hab.le i)
  · exact ⟨0, mem_range.mpr hm, hmono (Nat.add_lt_add_right hab 0)⟩

private theorem first_prime_lower (m k : ℕ) : m * Nat.nth Nat.Prime k ≤ primeBlockSum m k := by
  calc
    _ = ∑ _i ∈ range m, Nat.nth Nat.Prime k := by simp
    _ ≤ _ := sum_le_sum (fun i _ =>
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_add_right k i))

private theorem block_pos {m : ℕ} (hm : 0 < m) (k : ℕ) :
    0 < primeBlockSum m k :=
  (Nat.mul_pos hm (Nat.prime_nth_prime k).pos).trans_le (first_prime_lower m k)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a001043.R1.H2.R2.lean (via LTS Wiki)
private theorem nth_prime_reciprocal_not_summable :
    ¬ Summable (fun n : ℕ => (1 : ℝ) / Nat.nth Nat.Prime n) := by
  let f : ℕ → Nat.Primes := fun n => ⟨Nat.nth Nat.Prime n, Nat.prime_nth_prime n⟩
  let e : ℕ ≃ Nat.Primes := Equiv.ofBijective f ⟨?_, ?_⟩
  · intro h
    apply Nat.Primes.not_summable_one_div
    exact e.summable_iff.mp h
  · intro a b hab
    exact Nat.nth_injective Nat.infinite_setOfPred_prime (congrArg Subtype.val hab)
  · intro p
    obtain ⟨n, hn⟩ := Nat.subset_range_nth p.property
    exact ⟨n, Subtype.ext hn⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a001043.R1.H2.R2.lean (via LTS Wiki)
private theorem block_not_summable {m : ℕ} (hm : 0 < m) :
    ¬ Summable (fun n : ℕ => (1 : ℝ) / primeBlockSum m n) := by
  intro h
  apply nth_prime_reciprocal_not_summable
  apply (summable_nat_add_iff (m - 1)).mp
  apply (h.mul_left (m : ℝ)).of_norm_bounded
  intro n
  have hmax : primeBlockSum m n ≤ m * Nat.nth Nat.Prime (n + (m - 1)) := by
    calc
      _ ≤ ∑ _i ∈ range m, Nat.nth Nat.Prime (n + (m - 1)) := by
        unfold primeBlockSum
        apply sum_le_sum
        intro i hi
        exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
          (by have hi' := mem_range.mp hi; omega)
      _ = _ := by simp
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hp : (0 : ℝ) < (Nat.nth Nat.Prime (n + (m - 1)) : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime _).pos
  have hb : (0 : ℝ) < primeBlockSum m n := by exact_mod_cast block_pos hm n
  rw [mul_one_div, div_le_div_iff₀ hp hb, one_mul]
  exact_mod_cast hmax

private theorem nth_prime_linear (k : ℕ) : 2 * k + 1 ≤ Nat.nth Nat.Prime k := by
  have hodd (j : ℕ) : Odd (Nat.nth Nat.Prime (j + 1)) :=
    (Nat.prime_nth_prime _).odd_of_ne_two (by have := Nat.add_two_le_nth_prime (j + 1); omega)
  rcases k with _ | k
  · exact (Nat.prime_nth_prime 0).one_le
  induction k with
  | zero => simp [Nat.nth_prime_one_eq_three]
  | succ k ih =>
    have hlt : Nat.nth Nat.Prime (k + 1) < Nat.nth Nat.Prime (k + 1 + 1) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)
    obtain ⟨a, ha⟩ := hodd k
    obtain ⟨b, hb⟩ := hodd (k + 1)
    change 2 * (k + 1) + 1 ≤ Nat.nth Nat.Prime (k + 1) at ih
    change 2 * (k + 1 + 1) + 1 ≤ Nat.nth Nat.Prime (k + 1 + 1)
    rw [ha, hb] at hlt
    rw [ha] at ih
    rw [hb]
    omega

private theorem pair_block (k : ℕ) :
    primeBlockSum 2 k = Nat.nth Nat.Prime k + Nat.nth Nat.Prime (k + 1) := by
  simp [primeBlockSum, Finset.sum_range_succ]

private theorem first_blocks_small {m : ℕ} (hm : 2 ≤ m) :
    (∑ k ∈ range 32, (1 : ℚ) / primeBlockSum m k) < 1 := by
  have certificate :
      (∑ k ∈ range 32, if k = 0 then (1 : ℚ) / 5 else 1 / (4 * ((k : ℚ) + 1))) < 1 := by
    decide +kernel
  refine (sum_le_sum fun k _ => ?_).trans_lt certificate
  have hpair : primeBlockSum 2 k ≤ primeBlockSum m k := by
    unfold primeBlockSum
    apply sum_le_sum_of_subset_of_nonneg (range_mono hm)
    intro i _ _
    positivity
  by_cases hk : k = 0
  · subst k
    simp only [if_true]
    have h5 : 5 ≤ primeBlockSum m 0 := by
      simpa [pair_block, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three] using hpair
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h5)
  · simp only [if_neg hk]
    rw [pair_block] at hpair
    have hk1 := nth_prime_linear k
    have hk2 := nth_prime_linear (k + 1)
    have h4 : 4 * (k + 1) ≤ primeBlockSum m k := by omega
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h4)

private theorem expansion_of_small_remainders {m : ℕ} (hm : 2 ≤ m) {q : ℚ} (hq : 1 < q)
    (small : ∀ r : ℚ, 0 < r → r < 1 / (65 * (m : ℚ)) → HasPrimeBlockExpansion m r) :
    HasPrimeBlockExpansion m q := by
  classical
  have hmpos : 0 < m := by omega
  let w : ℕ → ℚ := fun k => 1 / primeBlockSum m k
  let s : ℕ → ℚ := fun n => ∑ j ∈ range n, w j
  have hwpos (k : ℕ) : 0 < w k := one_div_pos.mpr (by exact_mod_cast block_pos hmpos k)
  have hwanti : Antitone w := by
    intro a b hab
    apply one_div_le_one_div_of_le (by exact_mod_cast block_pos hmpos a)
    exact_mod_cast (block_strictMono hmpos).monotone hab
  have hsmono : Monotone s := by
    apply monotone_nat_of_le_succ
    intro n
    change s n ≤ ∑ j ∈ range (n + 1), w j
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (hwpos n).le
  have crossing : ∃ n, q < s n := by
    by_contra! hbounded
    apply block_not_summable hmpos
    apply summable_of_sum_range_le (c := (q : ℝ)) (by intro; positivity)
    intro n
    have hreal : ((∑ j ∈ range n, (1 : ℚ) / primeBlockSum m j : ℚ) : ℝ) ≤ (q : ℝ) :=
      Rat.cast_mono (hbounded n)
    push_cast at hreal
    exact hreal
  let n := Nat.find crossing
  have hn : q < s n := Nat.find_spec crossing
  have hn32 : 32 < n := by
    by_contra! h
    have hs32 : s 32 < 1 := first_blocks_small hm
    exact (not_lt_of_ge ((hsmono h).trans (hs32.trans hq).le)) hn
  let k := n - 1
  have hkn : k + 1 = n := by omega
  have hk32 : 32 ≤ k := by omega
  have hpre : s k ≤ q := by
    by_contra! h
    have hmin := Nat.find_min' crossing h
    change n ≤ k at hmin
    omega
  let r := q - s k
  have hr0 : 0 ≤ r := sub_nonneg.mpr hpre
  have hrl : r < w k := by
    rw [← hkn] at hn
    change q < ∑ j ∈ range (k + 1), w j at hn
    rw [sum_range_succ] at hn
    exact sub_lt_iff_lt_add'.mpr hn
  have hden : 65 * m ≤ primeBlockSum m k := by
    rw [mul_comm]
    have hprime : 65 ≤ Nat.nth Nat.Prime k := by have := nth_prime_linear k; omega
    exact (Nat.mul_le_mul_left m hprime).trans (first_prime_lower m k)
  have hwsmall : w k ≤ 1 / (65 * (m : ℚ)) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hden)
  let P := (range k).image (primeBlockSum m)
  have hP (d : ℕ) (hd : d ∈ P) : 0 < d ∧ ∃ j : ℕ, d = primeBlockSum m j := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hd
    exact ⟨block_pos hmpos j, j, rfl⟩
  have hPs : (∑ d ∈ P, (1 : ℚ) / d) = s k := by
    exact sum_image fun a _ b _ h => (block_strictMono hmpos).injective h
  by_cases hr : r = 0
  · exact ⟨P, hP, hPs.trans (sub_eq_zero.mp hr).symm⟩
  obtain ⟨R, hR, hRs⟩ := small r (lt_of_le_of_ne hr0 (Ne.symm hr)) (hrl.trans_le hwsmall)
  have dis : Disjoint P R := by
    apply disjoint_left.mpr
    intro d hd hdR
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    have hwle : w j ≤ r := by
      rw [← hRs]
      exact single_le_sum (f := fun t : ℕ => (1 : ℚ) / t) (fun _ _ => by positivity) hdR
    exact (not_lt_of_ge ((hwanti (mem_range.mp hj).le).trans hwle)) hrl
  refine ⟨P ∪ R, fun d hd => (mem_union.mp hd).elim (hP d) (hR d), ?_⟩
  rw [sum_union dis, hPs, hRs]
  dsimp [r]
  ring

/-- The two-prime case only needs fractions strictly below `1/130`. -/
def H1 : Prop := ∀ r : ℚ, 0 < r → r < 1 / 130 → HasPrimeBlockExpansion 2 r

/-- Longer even blocks only need fractions strictly below `1/(65m)`. -/
def H2 : Prop := ∀ m : ℕ, 2 < m → Even m → ∀ r : ℚ,
  0 < r → r < 1 / (65 * (m : ℚ)) → HasPrimeBlockExpansion m r

theorem main : H1 → H2 → OMA.R_oeis_a001043_R4.H2 := by
  intro two longer m hm he q hq
  have hm2 : 2 ≤ m := by obtain ⟨k, hk⟩ := he; omega
  apply expansion_of_small_remainders hm2 hq
  obtain rfl | hlong := eq_or_lt_of_le hm2
  · norm_num
    exact two
  · exact longer m hlong he

end OMA.R_oeis_a001043_R4_H2_R1
