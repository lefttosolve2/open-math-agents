import OMAStatements.S_oeis_a356015

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OEIS_A356015_Proof

open Filter Topology Finset

private noncomputable def term (j : ℕ) : ℝ :=
  Real.log (1 + 1 / ((j + 1 : ℕ) : ℝ)) / ((j + 1).factorial : ℝ)

private noncomputable def cVal : ℝ := ∑' j : ℕ, term j

private lemma two_pow_le_factorial_succ (j : ℕ) : 2 ^ j ≤ (j + 1).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma factorial_add_ge (k : ℕ) :
    (12 : ℕ).factorial * 2 ^ k ≤ (k + 12).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, Nat.succ_add, Nat.factorial_succ]
    calc (12 : ℕ).factorial * 2 ^ k * 2
        ≤ (k + 12).factorial * 2 := Nat.mul_le_mul_right 2 ih
      _ = 2 * (k + 12).factorial := mul_comm _ _
      _ ≤ (k + 12 + 1) * (k + 12).factorial := Nat.mul_le_mul_right _ (by omega)

private lemma summable_inv_factorial_succ :
    Summable (fun j : ℕ => (1 : ℝ) / ((j + 1).factorial : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) summable_geometric_two
  have h1 : (2 : ℝ) ^ j ≤ ((j + 1).factorial : ℝ) := by
    exact_mod_cast two_pow_le_factorial_succ j
  have h2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rw [one_div_pow]
  exact one_div_le_one_div_of_le h2 h1

private lemma term_nonneg (j : ℕ) : 0 ≤ term j := by
  unfold term
  apply div_nonneg
  · apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / ((j + 1 : ℕ) : ℝ) := by positivity
    linarith
  · positivity

private lemma term_le_inv_factorial (j : ℕ) :
    term j ≤ 1 / ((j + 1).factorial : ℝ) := by
  unfold term
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hpos : (0 : ℝ) < 1 + 1 / ((j + 1 : ℕ) : ℝ) := by positivity
  have hlog : Real.log (1 + 1 / ((j + 1 : ℕ) : ℝ)) ≤ 1 / ((j + 1 : ℕ) : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  have h1 : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.succ_pos j
  exact hlog.trans h1

private lemma summable_term : Summable term :=
  Summable.of_nonneg_of_le term_nonneg term_le_inv_factorial summable_inv_factorial_succ

private noncomputable def artanhPartial (x : ℝ) (N : ℕ) : ℝ :=
  2 * ∑ r ∈ Finset.range N, x ^ (2 * r + 1) / (2 * r + 1 : ℝ)

private lemma hasDerivAt_artanh_diff (N : ℕ) {t : ℝ} (ht1 : 0 < 1 + t) (ht2 : 0 < 1 - t) :
    HasDerivAt (fun s => Real.log ((1 + s) / (1 - s)) - artanhPartial s N)
      (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
  have h1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
    have := ((hasDerivAt_id t).const_add 1).log (ne_of_gt ht1)
    simpa using this
  have h2 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
    have := ((hasDerivAt_id t).const_sub 1).log (ne_of_gt ht2)
    simpa using this
  have hlog : HasDerivAt (fun s => Real.log ((1 + s) / (1 - s)))
      (2 / (1 - t ^ 2)) t := by
    have hsub := h1.sub h2
    have heq : (fun s => Real.log ((1 + s) / (1 - s))) =ᶠ[𝓝 t]
        (fun s => Real.log (1 + s) - Real.log (1 - s)) := by
      have ho1 : ∀ᶠ s in 𝓝 t, 0 < 1 + s :=
        (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds ht1)
      have ho2 : ∀ᶠ s in 𝓝 t, 0 < 1 - s :=
        (continuous_const.sub continuous_id).continuousAt.eventually (lt_mem_nhds ht2)
      filter_upwards [ho1, ho2] with s hs1 hs2
      exact Real.log_div (ne_of_gt hs1) (ne_of_gt hs2)
    have hd : 1 / (1 + t) - -1 / (1 - t) = 2 / (1 - t ^ 2) := by
      have hne1 : 1 + t ≠ 0 := ne_of_gt ht1
      have hne2 : 1 - t ≠ 0 := ne_of_gt ht2
      have hne3 : 1 - t ^ 2 ≠ 0 := by nlinarith
      field_simp
      ring
    rw [hd] at hsub
    exact hsub.congr_of_eventuallyEq heq
  have hsum : HasDerivAt (fun s => artanhPartial s N)
      (2 * ∑ r ∈ Finset.range N, t ^ (2 * r)) t := by
    unfold artanhPartial
    apply HasDerivAt.const_mul
    have hterm : ∀ r ∈ Finset.range N,
        HasDerivAt (fun s : ℝ => s ^ (2 * r + 1) / (2 * r + 1 : ℝ)) (t ^ (2 * r)) t := by
      intro r _
      have hd1 := hasDerivAt_pow (2 * r + 1) t
      have hd2 := hd1.div_const (2 * r + 1 : ℝ)
      have hne : (2 * r + 1 : ℝ) ≠ 0 := by positivity
      have hsimp : ((2 * r + 1 : ℕ) : ℝ) * t ^ (2 * r + 1 - 1) / (2 * r + 1 : ℝ) = t ^ (2 * r) := by
        push_cast
        field_simp
      rwa [hsimp] at hd2
    exact HasDerivAt.fun_sum hterm
  have hdiff := hlog.sub hsum
  have hval : 2 / (1 - t ^ 2) - 2 * ∑ r ∈ Finset.range N, t ^ (2 * r) =
      2 * t ^ (2 * N) / (1 - t ^ 2) := by
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hgeom : (∑ r ∈ Finset.range N, (t ^ 2) ^ r) * (t ^ 2 - 1) = (t ^ 2) ^ N - 1 :=
      geom_sum_mul (t ^ 2) N
    have hpow : ∀ r, (t ^ 2) ^ r = t ^ (2 * r) := fun r => by rw [← pow_mul]
    simp_rw [hpow] at hgeom
    field_simp
    linarith
  rwa [hval] at hdiff

private lemma log_artanh_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    artanhPartial x N ≤ Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) ≤
      artanhPartial x N + 2 * x ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - x ^ 2)) := by
  let f : ℝ → ℝ := fun s => Real.log ((1 + s) / (1 - s)) - artanhPartial s N
  have hf_deriv : ∀ t ∈ Set.Icc 0 x, HasDerivAt f (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    exact hasDerivAt_artanh_diff N (by linarith [ht.1]) (by linarith [ht.2])
  have hf_diff : DifferentiableOn ℝ f (Set.Icc 0 x) :=
    fun t ht => (hf_deriv t ht).differentiableAt.differentiableWithinAt
  have hf_mono : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hf_diff.continuousOn
      (hf_diff.mono interior_subset)
    intro t ht
    have htm : t ∈ Set.Icc 0 x := interior_subset ht
    rw [(hf_deriv t htm).deriv]
    have ht0 : 0 ≤ t := htm.1
    have h1 : 0 < 1 - t ^ 2 := by nlinarith [htm.1, htm.2]
    positivity
  have hf0 : f 0 = 0 := by
    simp [f, artanhPartial]
  have hlo : artanhPartial x N ≤ Real.log ((1 + x) / (1 - x)) := by
    have := hf_mono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    linarith
  let h : ℝ → ℝ := fun s =>
    2 * s ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - x ^ 2)) - f s
  have hh_deriv : ∀ t ∈ Set.Icc 0 x,
      HasDerivAt h (2 * t ^ (2 * N) / (1 - x ^ 2) - 2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have hp := ((hasDerivAt_pow (2 * N + 1) t).const_mul 2).div_const
      ((2 * N + 1 : ℝ) * (1 - x ^ 2))
    have hne1 : (2 * N + 1 : ℝ) ≠ 0 := by positivity
    have hne2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    have hsimp : 2 * (((2 * N + 1 : ℕ) : ℝ) * t ^ (2 * N + 1 - 1)) /
        ((2 * N + 1 : ℝ) * (1 - x ^ 2)) = 2 * t ^ (2 * N) / (1 - x ^ 2) := by
      push_cast
      field_simp
    rw [hsimp] at hp
    exact hp.sub (hf_deriv t ht)
  have hh_diff : DifferentiableOn ℝ h (Set.Icc 0 x) :=
    fun t ht => (hh_deriv t ht).differentiableAt.differentiableWithinAt
  have hh_mono : MonotoneOn h (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hh_diff.continuousOn
      (hh_diff.mono interior_subset)
    intro t ht
    have htm : t ∈ Set.Icc 0 x := interior_subset ht
    rw [(hh_deriv t htm).deriv]
    have ht0 : 0 ≤ t := htm.1
    have h1 : 0 < 1 - x ^ 2 := by nlinarith
    have h2 : 1 - x ^ 2 ≤ 1 - t ^ 2 := by nlinarith [htm.1, htm.2]
    have hnum : 0 ≤ 2 * t ^ (2 * N) := by positivity
    have hdiv := div_le_div_of_nonneg_left hnum h1 h2
    linarith
  have hh0 : h 0 = 0 := by
    simp [h, hf0]
  have hhi : Real.log ((1 + x) / (1 - x)) ≤
      artanhPartial x N + 2 * x ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - x ^ 2)) := by
    have := hh_mono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    rw [hh0] at this
    dsimp only [h, f] at this
    linarith
  exact ⟨hlo, hhi⟩

private def loTermQ (m N : ℕ) : ℚ :=
  (2 * ∑ r ∈ Finset.range N, (1 / (2 * m + 1 : ℚ)) ^ (2 * r + 1) / (2 * r + 1 : ℚ)) /
    (m.factorial : ℚ)

private def hiTermQ (m N : ℕ) : ℚ :=
  loTermQ m N +
    (2 * (1 / (2 * m + 1 : ℚ)) ^ (2 * N + 1) /
      ((2 * N + 1 : ℚ) * (1 - (1 / (2 * m + 1 : ℚ)) ^ 2))) / (m.factorial : ℚ)

private lemma term_bounds_Q (j N : ℕ) :
    (loTermQ (j + 1) N : ℝ) ≤ term j ∧ term j ≤ (hiTermQ (j + 1) N : ℝ) := by
  let m := j + 1
  let x : ℝ := 1 / (2 * (m : ℝ) + 1)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    rw [div_lt_one (by positivity)]
    have hm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_pos j
    linarith
  have harg : (1 + x) / (1 - x) = 1 + 1 / (m : ℝ) := by
    have hm : (m : ℝ) ≠ 0 := by positivity
    have h2m : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [x]
    field_simp
    ring
  have ⟨hlo, hhi⟩ := log_artanh_bounds hx0 hx1 N
  rw [harg] at hlo hhi
  have hfac : (0 : ℝ) ≤ (m.factorial : ℝ) := by positivity
  constructor
  · have hcast : (loTermQ m N : ℝ) = artanhPartial x N / (m.factorial : ℝ) := by
      simp [loTermQ, artanhPartial, x]
    rw [hcast]
    exact div_le_div_of_nonneg_right hlo hfac
  · have hcast : (hiTermQ m N : ℝ) =
        (artanhPartial x N + 2 * x ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - x ^ 2))) /
          (m.factorial : ℝ) := by
      simp [hiTermQ, loTermQ, artanhPartial, x, add_div]
    rw [hcast]
    exact div_le_div_of_nonneg_right hhi hfac

private def truncOrder : ℕ → ℕ
  | 0 => 10
  | 1 => 6
  | 2 => 5
  | 3 => 4
  | 4 => 3
  | 5 => 3
  | 6 => 2
  | 7 => 2
  | _ => 1

private lemma cVal_tail_le :
    ∑' k : ℕ, term (k + 11) ≤ 2 / ((12 : ℕ).factorial : ℝ) := by
  have hsum_geom : Summable (fun k : ℕ => (1 / ((12 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ k) :=
    summable_geometric_two.mul_left _
  have hsum_tail : Summable (fun k : ℕ => term (k + 11)) :=
    summable_term.comp_injective (add_left_injective 11)
  have hle : ∀ k : ℕ, term (k + 11) ≤ (1 / ((12 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
    intro k
    have h1 := term_le_inv_factorial (k + 11)
    have h2 : ((12 : ℕ).factorial : ℝ) * (2 : ℝ) ^ k ≤ ((k + 11 + 1).factorial : ℝ) := by
      exact_mod_cast factorial_add_ge k
    have hpos : (0 : ℝ) < ((12 : ℕ).factorial : ℝ) * (2 : ℝ) ^ k := by positivity
    have h3 : 1 / ((k + 11 + 1).factorial : ℝ) ≤
        1 / (((12 : ℕ).factorial : ℝ) * (2 : ℝ) ^ k) :=
      one_div_le_one_div_of_le hpos h2
    have h4 : 1 / (((12 : ℕ).factorial : ℝ) * (2 : ℝ) ^ k) =
        (1 / ((12 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
      rw [one_div_pow, one_div_mul_one_div]
    linarith
  calc ∑' k : ℕ, term (k + 11)
      ≤ ∑' k : ℕ, (1 / ((12 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ k :=
        Summable.tsum_le_tsum hle hsum_tail hsum_geom
    _ = (1 / ((12 : ℕ).factorial : ℝ)) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
    _ = (1 / ((12 : ℕ).factorial : ℝ)) * 2 := by rw [tsum_geometric_two]
    _ = 2 / ((12 : ℕ).factorial : ℝ) := by ring

private lemma loSumQ_ge :
    (95488757 / 100000000 : ℚ) ≤
      ∑ j ∈ Finset.range 11, loTermQ (j + 1) (truncOrder j) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, loTermQ, truncOrder, Nat.factorial]
  norm_num

private lemma hiSumQ_le :
    (∑ j ∈ Finset.range 11, hiTermQ (j + 1) (truncOrder j)) + 2 / ((12 : ℕ).factorial : ℚ) ≤
      (95488758 / 100000000 : ℚ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hiTermQ, loTermQ, truncOrder,
    Nat.factorial]
  norm_num

private lemma cVal_bounds : (0.95488757 : ℝ) ≤ cVal ∧ cVal ≤ 0.95488758 := by
  have hsplit : ∑ j ∈ Finset.range 11, term j + ∑' k : ℕ, term (k + 11) = cVal :=
    summable_term.sum_add_tsum_nat_add 11
  constructor
  · have htail_nn : 0 ≤ ∑' k : ℕ, term (k + 11) := tsum_nonneg (fun k => term_nonneg _)
    have hsum_lo : (∑ j ∈ Finset.range 11, loTermQ (j + 1) (truncOrder j) : ℚ) ≤
        ∑ j ∈ Finset.range 11, term j := by
      rw [Rat.cast_sum]
      exact Finset.sum_le_sum (fun j _ => (term_bounds_Q j (truncOrder j)).1)
    have hq : (0.95488757 : ℝ) ≤ ((∑ j ∈ Finset.range 11, loTermQ (j + 1) (truncOrder j) : ℚ) : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr loSumQ_ge
      norm_num at this ⊢
      exact this
    linarith
  · have hsum_hi : ∑ j ∈ Finset.range 11, term j ≤
        ((∑ j ∈ Finset.range 11, hiTermQ (j + 1) (truncOrder j) : ℚ) : ℝ) := by
      rw [Rat.cast_sum]
      exact Finset.sum_le_sum (fun j _ => (term_bounds_Q j (truncOrder j)).2)
    have htail_hi := cVal_tail_le
    have hq : ((∑ j ∈ Finset.range 11, hiTermQ (j + 1) (truncOrder j) : ℚ) : ℝ) +
        2 / ((12 : ℕ).factorial : ℝ) ≤ (0.95488758 : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr hiSumQ_le
      push_cast at this
      norm_num at this ⊢
      exact this
    linarith

private lemma filter_div_eq_Ioc {n j : ℕ} (hj1 : 1 ≤ j) :
    (Finset.Icc 1 n).filter (fun k => n / k = j) = Finset.Ioc (n / (j + 1)) (n / j) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hk1, _⟩, hdiv⟩
    have hjpos : 0 < j := by omega
    have h1 : k * j ≤ n := by
      rw [← hdiv]
      exact Nat.mul_div_le n k
    have h2 : n < k * (j + 1) := by
      rw [← hdiv]
      exact Nat.lt_mul_div_succ n (by omega)
    exact ⟨(Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).mpr (by linarith),
           (Nat.le_div_iff_mul_le hjpos).mpr h1⟩
  · rintro ⟨hlt, hle⟩
    have hjpos : 0 < j := by omega
    have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
    have hkn : k ≤ n := le_trans hle (Nat.div_le_self n j)
    have hmul1 : j * k ≤ n := by
      have := (Nat.le_div_iff_mul_le hjpos).mp hle
      linarith
    have hmul2 : n < (j + 1) * k := by
      have := (Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).mp hlt
      linarith
    have hdiv1 : j ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr hmul1
    have hdiv2 : n / k < j + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hmul2
    exact ⟨⟨hk1, hkn⟩, by omega⟩

private noncomputable def g (n j : ℕ) : ℝ :=
  if j < n then
    (1 / ((j + 1).factorial : ℝ)) *
      ∑ k ∈ Finset.Ioc (n / (j + 2)) (n / (j + 1)), (1 / (k : ℝ))
  else 0

private lemma a_div_factorial_eq_tsum (n : ℕ) :
    (OMA.S_oeis_a356015.a n : ℝ) / (n.factorial : ℝ) = ∑' j : ℕ, g n j := by
  have htsum : ∑' j : ℕ, g n j = ∑ j ∈ Finset.range n, g n j := by
    apply tsum_eq_sum
    intro j hj
    simp [g, Finset.mem_range.not.mp hj]
  rw [htsum]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have ha : (OMA.S_oeis_a356015.a n : ℝ) / (n.factorial : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) * ((n / k).factorial : ℝ)) := by
    unfold OMA.S_oeis_a356015.a
    push_cast
    rw [mul_div_cancel_left₀ _ hfac]
  rw [ha]
  have hmaps : ∀ k ∈ Finset.Icc 1 n, n / k ∈ Finset.Icc 1 n := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    exact ⟨Nat.div_pos hk.2 (by omega), Nat.div_le_self n k⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hsum_Icc : ∑ j ∈ Finset.Icc 1 n,
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => n / k = j),
        (1 : ℝ) / ((k : ℝ) * ((n / k).factorial : ℝ)) =
      ∑ j ∈ Finset.Icc 1 n,
        (1 / (j.factorial : ℝ)) * ∑ k ∈ Finset.Ioc (n / (j + 1)) (n / j), (1 / (k : ℝ)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    have hinner : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => n / k = j),
        (1 : ℝ) / ((k : ℝ) * ((n / k).factorial : ℝ)) =
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k => n / k = j),
          (1 / (j.factorial : ℝ)) * (1 / (k : ℝ)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
      ring
    rw [hinner, ← Finset.mul_sum, filter_div_eq_Ioc hj.1]
  rw [hsum_Icc]
  symm
  refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    simp [g, Finset.mem_range.mp hj]

private lemma g_norm_le (n j : ℕ) : ‖g n j‖ ≤ 2 / ((j + 1).factorial : ℝ) := by
  have hnn : 0 ≤ g n j := by
    unfold g
    split_ifs
    · apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg (fun k _ => by positivity)
    · exact le_rfl
  rw [Real.norm_of_nonneg hnn]
  unfold g
  split_ifs with hjn
  · rw [show (2 : ℝ) / ((j + 1).factorial : ℝ) = (1 / ((j + 1).factorial : ℝ)) * 2 by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let a := n / (j + 2)
    let b := n / (j + 1)
    have hsum_le : ∑ k ∈ Finset.Ioc a b, (1 / (k : ℝ)) ≤
        ((Finset.Ioc a b).card : ℝ) * (1 / ((a + 1 : ℕ) : ℝ)) := by
      calc ∑ k ∈ Finset.Ioc a b, (1 / (k : ℝ))
          ≤ ∑ _k ∈ Finset.Ioc a b, (1 / ((a + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hka : a + 1 ≤ k := (Finset.mem_Ioc.mp hk).1
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hka)
        _ = ((Finset.Ioc a b).card : ℝ) * (1 / ((a + 1 : ℕ) : ℝ)) := by simp
    have hcard : (Finset.Ioc a b).card ≤ b := by
      rw [Nat.card_Ioc]
      exact Nat.sub_le b a
    have hnat : b ≤ 2 * (a + 1) := by
      have hlt : n < (j + 2) * (a + 1) := Nat.lt_mul_div_succ n (by omega)
      have hle : (j + 1) * b ≤ n := Nat.mul_div_le n (j + 1)
      have h2 : (j + 2) * (a + 1) ≤ 2 * (j + 1) * (a + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hreal : (b : ℝ) ≤ 2 * ((a + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    calc ∑ k ∈ Finset.Ioc a b, (1 / (k : ℝ))
        ≤ ((Finset.Ioc a b).card : ℝ) * (1 / ((a + 1 : ℕ) : ℝ)) := hsum_le
      _ ≤ (b : ℝ) * (1 / ((a + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ (2 * ((a + 1 : ℕ) : ℝ)) * (1 / ((a + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hreal (by positivity)
      _ = 2 := by field_simp
  · positivity

private lemma harmonic_Ioc_bounds {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.Ioc a b, (1 / (k : ℝ)) ∧
    ∑ k ∈ Finset.Ioc a b, (1 / (k : ℝ)) ≤
      Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have ha0 : (a : ℝ) ≠ 0 := by positivity
    simp [div_self ha0]
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have hb1 : 1 ≤ b := le_trans ha hab
    have hlog_lo : Real.log (((b + 2 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) ≤ 1 / ((b + 1 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((b + 2 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) := by positivity
      have h := Real.log_le_sub_one_of_pos hpos
      have hsub : ((b + 2 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) - 1 = 1 / ((b + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    have hlog_hi : 1 / ((b + 1 : ℕ) : ℝ) ≤ Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) := by
      have hpos : (0 : ℝ) < (b : ℝ) / ((b + 1 : ℕ) : ℝ) := by positivity
      have h := Real.log_le_sub_one_of_pos hpos
      have hinv : Real.log ((b : ℝ) / ((b + 1 : ℕ) : ℝ)) =
          -Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      have hsub : (b : ℝ) / ((b + 1 : ℕ) : ℝ) - 1 = -(1 / ((b + 1 : ℕ) : ℝ)) := by
        have hb0 : (b : ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring
      linarith
    constructor
    · have hadd : Real.log (((b + 1 + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) =
          Real.log (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) +
            Real.log (((b + 2 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        have hne : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      linarith [ih.1]
    · have hadd : Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) =
          Real.log ((b : ℝ) / (a : ℝ)) + Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        have hne : (b : ℝ) ≠ 0 := by positivity
        field_simp
      linarith [ih.2]

private lemma tendsto_nat_div_over_self (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => ((n / d : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / (d : ℝ))) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlow : Tendsto (fun n : ℕ => 1 / (d : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 / (d : ℝ))) := by
    have := tendsto_const_nhds (x := 1 / (d : ℝ)) |>.sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlt : (n : ℝ) < (d : ℝ) * (((n / d : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ n hd
    have hle : (n : ℝ) / (d : ℝ) - 1 ≤ ((n / d : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hdR]
      linarith
    calc 1 / (d : ℝ) - 1 / (n : ℝ)
        = ((n : ℝ) / (d : ℝ) - 1) / (n : ℝ) := by field_simp
      _ ≤ ((n / d : ℕ) : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hle hnR.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.mul_div_le n d
    have hle : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdR]; linarith
    calc ((n / d : ℕ) : ℝ) / (n : ℝ)
        ≤ ((n : ℝ) / (d : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hle hnR.le
      _ = 1 / (d : ℝ) := by field_simp

private lemma tendsto_g (j : ℕ) : Tendsto (fun n => g n j) atTop (𝓝 (term j)) := by
  let m := j + 1
  have hm0 : 0 < m := Nat.succ_pos j
  have hm1 : 0 < m + 1 := Nat.succ_pos m
  have h1 := tendsto_nat_div_over_self m hm0
  have h2 := tendsto_nat_div_over_self (m + 1) hm1
  have h1' : Tendsto (fun n : ℕ => (((n / m + 1 : ℕ) : ℝ)) / (n : ℝ)) atTop (𝓝 (1 / (m : ℝ))) := by
    have h := h1.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    push_cast; rw [add_div]
  have h2' : Tendsto (fun n : ℕ => (((n / (m + 1) + 1 : ℕ) : ℝ)) / (n : ℝ)) atTop
      (𝓝 (1 / ((m + 1 : ℕ) : ℝ))) := by
    have h := h2.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    push_cast; rw [add_div]
  have hlim_eq : (1 / (m : ℝ)) / (1 / ((m + 1 : ℕ) : ℝ)) = 1 + 1 / (m : ℝ) := by
    have : (m : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  have hne : (1 / ((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hratio_hi : Tendsto (fun n : ℕ => ((n / m : ℕ) : ℝ) / ((n / (m + 1) : ℕ) : ℝ))
      atTop (𝓝 (1 + 1 / (m : ℝ))) := by
    have h := h1.div h2 hne
    rw [hlim_eq] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have : 0 < n := by omega
      positivity
    have ha0 : ((n / (m + 1) : ℕ) : ℝ) ≠ 0 := by
      have : 0 < n / (m + 1) := Nat.div_pos hn hm1
      positivity
    simp only [Pi.div_apply]
    field_simp
  have hratio_lo : Tendsto (fun n : ℕ => ((n / m + 1 : ℕ) : ℝ) / ((n / (m + 1) + 1 : ℕ) : ℝ))
      atTop (𝓝 (1 + 1 / (m : ℝ))) := by
    have h := h1'.div h2' hne
    rw [hlim_eq] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply]
    field_simp
  have hpos_lim : (1 + 1 / (m : ℝ)) ≠ 0 := by positivity
  have hlog_lo := (Real.continuousAt_log hpos_lim).tendsto.comp hratio_lo
  have hlog_hi := (Real.continuousAt_log hpos_lim).tendsto.comp hratio_hi
  have hharm : Tendsto (fun n : ℕ => ∑ k ∈ Finset.Ioc (n / (m + 1)) (n / m), (1 / (k : ℝ)))
      atTop (𝓝 (Real.log (1 + 1 / (m : ℝ)))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlog_lo hlog_hi ?_ ?_
    · filter_upwards [eventually_ge_atTop (m + 1)] with n hn
      exact (harmonic_Ioc_bounds (Nat.div_pos hn hm1) (Nat.div_le_div_left (by omega) hm0)).1
    · filter_upwards [eventually_ge_atTop (m + 1)] with n hn
      exact (harmonic_Ioc_bounds (Nat.div_pos hn hm1) (Nat.div_le_div_left (by omega) hm0)).2
  have hmul := hharm.const_mul (1 / (m.factorial : ℝ))
  have hterm : (1 / (m.factorial : ℝ)) * Real.log (1 + 1 / (m : ℝ)) = term j := by
    unfold term; ring
  rw [hterm] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (j + 1)] with n hn
  simp [g, m, Nat.lt_of_succ_le hn]

private lemma tendsto_a_div_factorial :
    Tendsto (fun n : ℕ => (OMA.S_oeis_a356015.a n : ℝ) / (n.factorial : ℝ)) atTop (𝓝 cVal) := by
  have hbound_sum : Summable (fun j : ℕ => (2 : ℝ) / ((j + 1).factorial : ℝ)) := by
    simpa [div_eq_mul_inv, mul_comm] using summable_inv_factorial_succ.mul_left 2
  have htsum : Tendsto (fun n : ℕ => ∑' j : ℕ, g n j) atTop (𝓝 cVal) :=
    tendsto_tsum_of_dominated_convergence hbound_sum tendsto_g
      (Eventually.of_forall fun n j => g_norm_le n j)
  exact htsum.congr fun n => (a_div_factorial_eq_tsum n).symm

end OEIS_A356015_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a356015.main := by
  refine ⟨OEIS_A356015_Proof.cVal, OEIS_A356015_Proof.cVal_bounds.1,
    OEIS_A356015_Proof.cVal_bounds.2, ?_⟩
  have hc_pos : 0 < OEIS_A356015_Proof.cVal := by linarith [OEIS_A356015_Proof.cVal_bounds.1]
  have hc_ne : OEIS_A356015_Proof.cVal ≠ 0 := ne_of_gt hc_pos
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h := OEIS_A356015_Proof.tendsto_a_div_factorial.div_const OEIS_A356015_Proof.cVal
    rw [div_self hc_ne] at h
    refine h.congr fun n => ?_
    simp only [Pi.div_apply]
    rw [div_div, mul_comm]
  · exact Filter.Eventually.of_forall fun n => mul_ne_zero hc_ne (by positivity)
