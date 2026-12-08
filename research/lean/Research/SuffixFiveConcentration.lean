import Research.SuffixFiveMoments

namespace PowerSuffix
open Finset DecimalDigitCounts

/-- Fraction of a translated exponent block whose padded suffix has digit-five
frequency at distance at least ε from 1/10. -/
noncomputable def exceptionalFraction (k start : ℕ) (ε : ℝ) : ℝ :=
  (((range (10^(k+4))).filter fun i =>
    ε ≤ |(fives (k+4) (3^(start+i)) : ℝ)/(k+4) - 1/10|).card : ℝ) / 10^(k+4)

/-- A two-sided concentration estimate, independent of the starting exponent. -/
theorem suffix_chebyshev (k start : ℕ) {ε : ℝ} (hε : 0 < ε) :
    exceptionalFraction k start ε ≤ 9 / (100*ε^2*(k+4)) := by
  classical
  let s := range (10^(k+4))
  let F (i : ℕ) : ℝ := fives (k+4) (3^(start+i))
  let d : ℝ := k+4
  have hd : 0 < d := by dsimp [d]; positivity
  let bad := s.filter fun i => ε ≤ |F i / d - 1/10|
  let L : ℝ := 10^(k+4)
  have hL : 0 < L := by dsimp [L]; positivity
  have score (i : ℕ) (hi : i ∈ bad) : (ε*(10*d))^2 ≤ (10*F i-d)^2 := by
    have hmem : ε ≤ |F i / d - 1/10| := (mem_filter.mp hi).2
    have eq : 10*F i-d = (F i/d-1/10)*(10*d) := by field_simp
    have habs : ε*(10*d) ≤ |10*F i-d| := by
      rw [eq,abs_mul,abs_of_pos (by positivity : 0 < 10*d)]
      exact mul_le_mul_of_nonneg_right hmem (by positivity)
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ ε*(10*d)) habs 2
  have hsum : (∑ i ∈ s, (10*F i - d)^2) ≤ 9*L*d := by
    have hs := suffix_second_moment k start (-4)
    change (∑ i ∈ range (10^(k+4)), (10*(fives (k+4) (3^(start+i)) : ℝ) - (k+4))^2) ≤ _
    simp_rw [show ∀ x : ℝ, x-(k+4) = x-k+(-4) by intro x; ring]
    rw [hs]
    dsimp [d,L]
    rw [pow_add]
    have hk : (0:ℝ) ≤ 10^k := by positivity
    nlinarith
  have hscaled : (bad.card : ℝ)*(ε*(10*d))^2 ≤ 9*L*d := calc
    _ = ∑ _i ∈ bad, (ε*(10*d))^2 := by simp
    _ ≤ ∑ i ∈ bad, (10*F i-d)^2 := sum_le_sum score
    _ ≤ ∑ i ∈ s, (10*F i-d)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg _)
    _ ≤ _ := hsum
  change (bad.card : ℝ)/L ≤ 9/(100*ε^2*d)
  apply (div_le_div_iff₀ hL (by positivity)).mpr
  apply le_of_mul_le_mul_right (a := d) _ hd
  calc
    _ = (bad.card : ℝ)*(ε*(10*d))^2 := by ring
    _ ≤ 9*L*d := hscaled
    _ = _ := by ring

/-- Uniform convergence in the starting exponent, for every positive tolerance. -/
theorem suffix_frequency_uniform {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ start, exceptionalFraction k start ε ≤ η := by
  obtain ⟨K,hK⟩ := exists_nat_gt (9/(100*ε^2*η))
  refine ⟨K,fun k hk start => (suffix_chebyshev k start hε).trans ?_⟩
  have hreal : (K : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 9/(100*ε^2*η) ≤ (k : ℝ)+4 := by linarith
  have hpos : 0 < 100*ε^2*η := by positivity
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    9 ≤ ((k : ℝ)+4)*(100*ε^2*η) := (div_le_iff₀ hpos).mp hd
    _ = _ := by ring

/-- A one-sided bound for any fixed proportion below one tenth of the k free digits. -/
theorem below_tenth_le {r : ℝ} (hr : r < 1/10) (k start : ℕ) (hk : 0 < k) :
    (((range (10^(k+4))).filter fun i =>
      (fives (k+4) (3^(start+i)) : ℝ) ≤ r*k).card : ℝ) / 10^(k+4)
       ≤ exceptionalFraction k start (1/10-r) := by
  classical
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hm,hh⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hm,?_⟩
  let x : ℝ := fives (k+4) (3^(start+i))
  change x ≤ r*k at hh
  change 1/10-r ≤ |x/(k+4)-1/10|
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hr0 : 0 ≤ r := by
    by_contra! neg
    have := mul_neg_of_neg_of_pos neg (by exact_mod_cast hk : 0 < (k : ℝ))
    linarith
  have hf : x/(k+4) ≤ r := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- The low-frequency proportion tends to zero uniformly in the start of the exponent block. -/
theorem below_tenth_uniform {r η : ℝ} (hr : r < 1/10) (hη : 0 < η) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ start,
      (((range (10^(k+4))).filter fun i =>
        (fives (k+4) (3^(start+i)) : ℝ) ≤ r*k).card : ℝ) / 10^(k+4) ≤ η := by
  obtain ⟨K,hK⟩ := suffix_frequency_uniform (sub_pos.mpr hr) hη
  exact ⟨max K 1,fun k hk start =>
    (below_tenth_le hr k start (by omega)).trans (hK k (by omega) start)⟩

end PowerSuffix
