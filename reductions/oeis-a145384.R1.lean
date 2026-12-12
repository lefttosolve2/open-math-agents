import OMAStatements.S_oeis_a145384

-- Reduction oeis-a145384.R1 of A145384: Fermat near misses between quartic endpoints.
-- Credit: @para1lel
-- The smaller cube root and the gap between the two larger roots determine a near miss.

namespace OMA.R_oeis_a145384_R1

open Filter Topology
open OMA.S_oeis_a145384 (IsNearMiss a b)

/-- Off the explicit quartic family, small gaps contribute subquartic pair counts. -/
def H1 : Prop := by
  classical
  let E (T : ℕ) (q : ℕ × ℕ) := 1 < q.1 ∧ 0 < q.2 ∧ q.2 ^ 3 ≠ 3 * (q.1 - 1) ∧
    ∃ y : ℕ, q.1 < y ∧ y + q.2 ≤ T ∧
      q.1 ^ 3 = q.2 * (3 * y ^ 2 + 3 * y * q.2 + q.2 ^ 2) + 1
  let C (T : ℕ) := ((Finset.range (T + 1)).product (Finset.range (T + 1))).filter (E T)
  exact Tendsto (fun T : ℕ => (((C T).filter fun q => q.2 ^ 4 ≤ 9 * T).card : ℝ) /
    Real.sqrt (Real.sqrt T)) atTop (𝓝 0)

/-- The complementary, larger gaps also contribute subquartic pair counts. -/
def H2 : Prop := by
  classical
  let E (T : ℕ) (q : ℕ × ℕ) := 1 < q.1 ∧ 0 < q.2 ∧ q.2 ^ 3 ≠ 3 * (q.1 - 1) ∧
    ∃ y : ℕ, q.1 < y ∧ y + q.2 ≤ T ∧
      q.1 ^ 3 = q.2 * (3 * y ^ 2 + 3 * y * q.2 + q.2 ^ 2) + 1
  let C (T : ℕ) := ((Finset.range (T + 1)).product (Finset.range (T + 1))).filter (E T)
  exact Tendsto (fun T : ℕ => (((C T).filter fun q => 9 * T < q.2 ^ 4).card : ℝ) /
    Real.sqrt (Real.sqrt T)) atTop (𝓝 0)

theorem gap_polynomial_strictMono {k : ℕ} (hk : 0 < k) :
    StrictMono (fun y : ℕ => k * (3 * y ^ 2 + 3 * y * k + k ^ 2) + 1) := by
  intro y z hyz
  have hsq : y ^ 2 ≤ z ^ 2 := by gcongr
  have hlin : 3 * y * k < 3 * z * k := by gcongr
  have hsum : 3 * y ^ 2 + 3 * y * k + k ^ 2 < 3 * z ^ 2 + 3 * z * k + k ^ 2 := by omega
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hsum hk) 1

theorem cubic_gap_family {x y k : ℕ} (hx : 1 < x) (hk : 0 < k)
    (hgap : x ^ 3 = k * (3 * y ^ 2 + 3 * y * k + k ^ 2) + 1)
    (hfamily : k ^ 3 = 3 * (x - 1)) : ∃ m : ℕ, y + k = b m := by
  have hdiv : 3 ∣ k := Nat.prime_three.dvd_of_dvd_pow ⟨x - 1, hfamily⟩
  obtain ⟨m, rfl⟩ := hdiv
  have hpred : x - 1 + 1 = x := Nat.sub_add_cancel (by omega)
  have hcubic : (3 * m) ^ 3 = 3 * (9 * m ^ 3) := by ring
  have hx' : x = 9 * m ^ 3 + 1 := by rw [hcubic] at hfamily; omega
  have hparam : (9 * m ^ 3 + 1) ^ 3 =
      3 * m * (3 * (9 * m ^ 4) ^ 2 + 3 * (9 * m ^ 4) * (3 * m) + (3 * m) ^ 2) + 1 := by ring
  have hy : y = 9 * m ^ 4 := (gap_polynomial_strictMono hk).injective (hgap.symm.trans (hx' ▸ hparam))
  exact ⟨m, by rw [hy]; rfl⟩

theorem quartic_endpoints_strictMono : StrictMono b := by
  intro k l hkl
  have hpow : k ^ 4 ≤ l ^ 4 := by gcongr
  unfold b
  omega

open Classical in
theorem near_miss_pair_count (N : ℕ) :
    let E (T : ℕ) (q : ℕ × ℕ) := 1 < q.1 ∧ 0 < q.2 ∧ q.2 ^ 3 ≠ 3 * (q.1 - 1) ∧
      ∃ y : ℕ, q.1 < y ∧ y + q.2 ≤ T ∧
        q.1 ^ 3 = q.2 * (3 * y ^ 2 + 3 * y * q.2 + q.2 ^ 2) + 1
    ∑ m ∈ Finset.Icc 1 N, a m ≤
      (((Finset.range (b N + 1)).product (Finset.range (b N + 1))).filter (E (b N))).card := by
  classical
  let E (T : ℕ) (q : ℕ × ℕ) := 1 < q.1 ∧ 0 < q.2 ∧ q.2 ^ 3 ≠ 3 * (q.1 - 1) ∧
    ∃ y : ℕ, q.1 < y ∧ y + q.2 ≤ T ∧
      q.1 ^ 3 = q.2 * (3 * y ^ 2 + 3 * y * q.2 + q.2 ^ 2) + 1
  let C := ((Finset.range (b N + 1)).product (Finset.range (b N + 1))).filter (E (b N))
  let W (m : ℕ) := (Finset.Ioo (b (m - 1)) (b m)).filter IsNearMiss
  let U := (Finset.Icc 1 N).biUnion W
  have hdisj : ((Finset.Icc 1 N : Finset ℕ) : Set ℕ).PairwiseDisjoint W := by
    intro i _ j _ hij
    apply Finset.disjoint_left.2
    intro z hi hj
    have hzi := Finset.mem_Ioo.1 (Finset.mem_filter.1 hi).1
    have hzj := Finset.mem_Ioo.1 (Finset.mem_filter.1 hj).1
    rcases lt_or_gt_of_ne hij with h | h
    · have hle := quartic_endpoints_strictMono.monotone (show i ≤ j - 1 by omega)
      omega
    · have hle := quartic_endpoints_strictMono.monotone (show j ≤ i - 1 by omega)
      omega
  change ∑ m ∈ Finset.Icc 1 N, (W m).card ≤ C.card
  rw [← Finset.card_biUnion hdisj]
  change U.card ≤ C.card
  have hmaps (z : ℕ) (hz : z ∈ U) : ∃ q : ℕ × ℕ, q ∈ C ∧ ∃ y : ℕ,
      z = y + q.2 ∧ q.1 ^ 3 = q.2 * (3 * y ^ 2 + 3 * y * q.2 + q.2 ^ 2) + 1 := by
    obtain ⟨m, hm, hz⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨hz, hmiss⟩ := Finset.mem_filter.1 hz
    obtain ⟨hleft, hright⟩ := Finset.mem_Ioo.1 hz
    have hheight : z ≤ b N := hright.le.trans (quartic_endpoints_strictMono.monotone (Finset.mem_Icc.1 hm).2)
    obtain ⟨x, y, hx, hxy, hyz, hcubes⟩ := hmiss
    let k := z - y
    have hk : 0 < k := by dsimp [k]; omega
    have hzk : z = y + k := by dsimp [k]; omega
    have heq : x ^ 3 = k * (3 * y ^ 2 + 3 * y * k + k ^ 2) + 1 := by
      rw [hzk, show (y + k) ^ 3 + 1 = k * (3 * y ^ 2 + 3 * y * k + k ^ 2) + 1 + y ^ 3 by ring] at hcubes
      exact Nat.add_right_cancel hcubes
    have hnon : k ^ 3 ≠ 3 * (x - 1) := by
      intro he
      obtain ⟨r, hr⟩ := cubic_gap_family hx hk heq he
      have hz' : z = b r := hzk.trans hr
      by_cases h : r < m
      · have hb := quartic_endpoints_strictMono.monotone (show r ≤ m - 1 by omega)
        omega
      · have hb := quartic_endpoints_strictMono.monotone (show m ≤ r by omega)
        omega
    refine ⟨(x, k), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩, y, hzk, heq⟩
    · exact Finset.mem_range.2 (by omega)
    · exact Finset.mem_range.2 (by omega)
    · exact ⟨hx, hk, hnon, y, hxy, hzk ▸ hheight, heq⟩
  choose! f hf using hmaps
  apply Finset.card_le_card_of_injOn f (fun z hz => (hf z hz).1)
  intro z hz w hw heq
  obtain ⟨_, y, hy, hyeq⟩ := hf z hz
  obtain ⟨hwC, y', hy', hy'eq⟩ := hf w hw
  rw [heq] at hy hyeq
  have hk := (Finset.mem_filter.1 hwC).2.2.1
  have hyy := (gap_polynomial_strictMono hk).injective (hyeq.symm.trans hy'eq)
  exact hy.trans ((congrArg (· + (f w).2) hyy).trans hy'.symm)

theorem quartic_height_bound {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (Real.sqrt (b n : ℝ)) ≤ 2 * (n : ℝ) := by
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ h₁ (by decide)
  have hb : (b n : ℝ) ≤ ((2 * (n : ℝ)) ^ 2) ^ 2 := by
    simp only [b, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    nlinarith only [hpow, show (0 : ℝ) ≤ n by positivity]
  have h := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hb)
  rwa [Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (by positivity)] at h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a145384.main := by
  classical
  intro hsmall hlarge
  let E (T : ℕ) (q : ℕ × ℕ) := 1 < q.1 ∧ 0 < q.2 ∧ q.2 ^ 3 ≠ 3 * (q.1 - 1) ∧
    ∃ y : ℕ, q.1 < y ∧ y + q.2 ≤ T ∧
      q.1 ^ 3 = q.2 * (3 * y ^ 2 + 3 * y * q.2 + q.2 ^ 2) + 1
  let C (T : ℕ) := ((Finset.range (T + 1)).product (Finset.range (T + 1))).filter (E T)
  let root (T : ℕ) := Real.sqrt (Real.sqrt (T : ℝ))
  have hs : Tendsto (fun T : ℕ => (((C T).filter fun q => q.2 ^ 4 ≤ 9 * T).card : ℝ) / root T)
      atTop (𝓝 0) := hsmall
  have hl : Tendsto (fun T : ℕ => (((C T).filter fun q => 9 * T < q.2 ^ 4).card : ℝ) / root T)
      atTop (𝓝 0) := hlarge
  have hcount : Tendsto (fun T : ℕ => ((C T).card : ℝ) / root T) atTop (𝓝 0) := by
    have h := hs.add hl
    simp only [add_zero] at h
    apply h.congr
    intro T
    have hp := Finset.card_filter_add_card_filter_not (s := C T) (fun q => q.2 ^ 4 ≤ 9 * T)
    simp only [not_le] at hp
    rw [← add_div, ← Nat.cast_add, hp]
  have hb : Tendsto b atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    unfold b
    omega
  have htop : Tendsto (fun n : ℕ => 2 * (((C (b n)).card : ℝ) / root (b n))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (hcount.comp hb).const_mul (2 : ℝ)
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ htop
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hroot : 0 < root (b n) := by
    dsimp [root, b]
    positivity
  have hc : (∑ m ∈ Finset.Icc 1 n, (a m : ℝ)) ≤ (C (b n)).card := by
    exact_mod_cast (near_miss_pair_count n)
  refine (div_le_div_of_nonneg_right hc hn'.le).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ hn' hroot]
  have hscale := mul_le_mul_of_nonneg_left (quartic_height_bound hn) (Nat.cast_nonneg (C (b n)).card)
  exact hscale.trans_eq (by ring)

end OMA.R_oeis_a145384_R1
