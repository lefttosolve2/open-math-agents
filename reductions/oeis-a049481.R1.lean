import OMAStatements.S_oeis_a049481

/-!
Source: https://oeis.org/A049481

Combine the prime number theorem normalization with the Hardy–Littlewood
counting asymptotic for pairs at gap 30. The local correction is
`2 * (3 - 1) / (3 - 2) * (5 - 1) / (5 - 2) = 16/3`.
-/

namespace OMA.R_oeis_a049481_R1

open OMA.S_oeis_a049481 Filter
open scoped Topology

private theorem twin_constant_pos : 0 < twinPrimeConst := by
  let q := fun n : ℕ => (Nat.nth Nat.Prime (n + 1) : ℝ) - 1
  have hq (n : ℕ) : (n : ℝ) + 2 ≤ q n := by
    have h := Nat.nth_prime_zero_eq_two ▸
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).add_le_nat (n + 1) 0
    have h' : n + 3 ≤ Nat.nth Nat.Prime (n + 1) := by omega
    have hr : (n : ℝ) + 3 ≤ (Nat.nth Nat.Prime (n + 1) : ℝ) := by exact_mod_cast h'
    dsimp [q]
    linarith
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2) ^ (2 : ℕ)) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
    simpa only [Nat.cast_add, Nat.cast_ofNat] using (summable_nat_add_iff 2).2 h
  have hminor : Summable (fun n : ℕ => (1 : ℝ) / q n ^ (2 : ℕ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
    have hbase : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hs : ((n : ℝ) + 2) ^ (2 : ℕ) ≤ q n ^ (2 : ℕ) := by
      gcongr
      exact hq n
    exact one_div_le_one_div_of_le (by positivity) hs
  have hpositive (n : ℕ) : 0 < 1 + -((1 : ℝ) / q n ^ (2 : ℕ)) := by
    have hq₂ : (2 : ℝ) ≤ q n := by linarith [hq n, Nat.cast_nonneg (α := ℝ) n]
    have hp : (1 : ℝ) < q n ^ (2 : ℕ) := by nlinarith
    have hs : (0 : ℝ) < q n ^ (2 : ℕ) := by linarith
    have hlt := (div_lt_one hs).2 hp
    linarith
  have hprod := Real.rexp_tsum_eq_tprod hpositive
    (Real.summable_log_one_add_of_summable hminor.neg)
  change 0 < ∏' n : ℕ, (1 - (1 : ℝ) / q n ^ (2 : ℕ))
  simp_rw [sub_eq_add_neg]
  rw [← hprod]
  exact Real.exp_pos _

/-- The Hardy–Littlewood gap-30 count, with all lower endpoints at most `x`. -/
def H1 : Prop :=
  let count := fun x : ℕ => ((Finset.range (x + 1)).filter
    (fun p => p.Prime ∧ (p + 30).Prime)).card
  Tendsto (fun x : ℕ => (count x : ℝ) * Real.log (x : ℝ) ^ 2 / (x : ℝ))
    atTop (𝓝 ((16 / 3 : ℝ) * twinPrimeConst))

/-- The prime number theorem normalization. -/
def H2 : Prop :=
  Tendsto (fun x : ℕ => (primePi x : ℝ) * Real.log (x : ℝ) / (x : ℝ)) atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a049481.main := by
  classical
  intro hpairs hprimes
  let P := fun p : ℕ => p.Prime ∧ (p + 30).Prime
  let pairCount := fun x : ℕ => ((Finset.range (x + 1)).filter P).card
  let g := fun x : ℕ => Real.log (x : ℝ) ^ 2 / (x : ℝ)
  let L := (16 / 3 : ℝ) * twinPrimeConst
  have hL : 0 < L := mul_pos (by norm_num) twin_constant_pos
  have hpair : Tendsto (fun x : ℕ => (pairCount x : ℝ) * g x) atTop (𝓝 L) := by
    change Tendsto (fun x : ℕ => (pairCount x : ℝ) * Real.log (x : ℝ) ^ 2 / (x : ℝ))
      atTop (𝓝 L) at hpairs
    simpa only [g, mul_div_assoc] using hpairs
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa [g, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hcount (x : ℕ) : pairCount x = Nat.count P (x + 1) :=
    (Nat.count_eq_card_filter_range (p := P) (x + 1)).symm
  have hinf : (Set.ofPred P).Infinite := by
    intro hfin
    let M := (hfin.toFinset.card : ℝ)
    have hM : Tendsto (fun x => M * g x) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := M)).mul hg)
    have hbounded : Tendsto (fun x : ℕ => (pairCount x : ℝ) * g x) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM (fun x => ?_) (fun x => ?_)
      · exact mul_nonneg (Nat.cast_nonneg _) (by dsimp [g]; positivity)
      · apply mul_le_mul_of_nonneg_right _ (by dsimp [g]; positivity)
        rw [hcount]
        change (Nat.count P (x + 1) : ℝ) ≤ (hfin.toFinset.card : ℝ)
        exact_mod_cast Nat.count_le_card hfin (x + 1)
    have hzero := tendsto_nhds_unique hpair hbounded
    linarith
  have ha : Tendsto a atTop atTop := (Nat.nth_strictMono hinf).tendsto_atTop
  have haP (n : ℕ) : P (a n) := Nat.nth_mem_of_infinite hinf n
  have hat (n : ℕ) : pairCount (a n) = n + 1 := by
    rw [hcount]
    exact Nat.count_nth_succ_of_infinite hinf n
  have hnum := hpair.comp ha
  have hden := hprimes.comp ha
  have hrat := hnum.div hden one_ne_zero
  rw [div_one] at hrat
  refine hrat.congr fun n => ?_
  have ha₂ : 2 ≤ a n := (haP n).1.two_le
  have ha₀ : (a n : ℝ) ≠ 0 := by exact_mod_cast (show a n ≠ 0 by omega)
  have halog : Real.log (a n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < a n by omega))).ne'
  have hp₀ : (primePi (a n) : ℝ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    apply Finset.card_ne_zero.mpr
    exact ⟨a n, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), (haP n).1⟩⟩
  change ((pairCount (a n) : ℝ) * (Real.log (a n : ℝ) ^ 2 / (a n : ℝ))) /
    ((primePi (a n) : ℝ) * Real.log (a n : ℝ) / (a n : ℝ)) = _
  rw [hat, Nat.cast_add, Nat.cast_one]
  field_simp

end OMA.R_oeis_a049481_R1
