import OMAStatements.S_mo_48026

namespace OMA.S_mo_48026

open Real Finset Filter Topology

private lemma likelihood_pos {m k : ℕ} {a : Fin m → ℝ} {b : Fin k → ℝ}
    (hb : ∀ j, 0 < b j) {s : ℝ} (hs : 0 < s) : 0 < likelihood a b s := by
  unfold likelihood
  refine mul_pos (Finset.prod_pos fun i _ => Real.exp_pos _) (Finset.prod_pos fun j _ => ?_)
  have h1 : -b j / s < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr (hb j)) hs
  linarith [Real.exp_lt_one_iff.mpr h1]

private noncomputable def logLik {m k : ℕ} (a : Fin m → ℝ) (b : Fin k → ℝ) (u : ℝ) : ℝ :=
  -(∑ i, a i) * u + ∑ j, Real.log (1 - Real.exp (-b j * u))

private lemma exp_logLik {m k : ℕ} (a : Fin m → ℝ) (b : Fin k → ℝ)
    (hb : ∀ j, 0 < b j) {u : ℝ} (hu : 0 < u) :
    Real.exp (logLik a b u) = likelihood a b u⁻¹ := by
  unfold logLik likelihood
  rw [Real.exp_add, Real.exp_sum]
  have h1 : Real.exp (-(∑ i, a i) * u) = ∏ i, Real.exp (-a i / u⁻¹) := by
    rw [← Real.exp_sum]
    congr 1
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_inv_eq_mul, neg_mul]
  rw [h1]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hpos : 0 < 1 - Real.exp (-b j * u) := by
    have hlt : -b j * u < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (hb j)) hu
    linarith [Real.exp_lt_one_iff.mpr hlt]
  rw [Real.exp_log hpos, div_inv_eq_mul, neg_mul]

private lemma hasDerivAt_logLik {m k : ℕ} (a : Fin m → ℝ) (b : Fin k → ℝ)
    (hb : ∀ j, 0 < b j) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (logLik a b) (odds b u - ∑ i, a i) u := by
  have hlin : HasDerivAt (fun x : ℝ => -(∑ i, a i) * x) (-(∑ i, a i)) u := by
    simpa using (hasDerivAt_id u).const_mul (-(∑ i, a i))
  have hsum : HasDerivAt (fun x : ℝ => ∑ j, Real.log (1 - Real.exp (-b j * x))) (odds b u) u := by
    unfold odds
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h1 : HasDerivAt (fun x : ℝ => -b j * x) (-b j) u := by
      simpa using (hasDerivAt_id u).const_mul (-b j)
    have h2 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-b j * x))
        (-(Real.exp (-b j * u) * -b j)) u := by
      simpa using (h1.exp).const_sub (1 : ℝ)
    have hpos : 1 - Real.exp (-b j * u) ≠ 0 := by
      have hlt : -b j * u < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (hb j)) hu
      linarith [Real.exp_lt_one_iff.mpr hlt]
    have h3 := h2.log hpos
    have heq : b j / (Real.exp (b j * u) - 1) =
        -(Real.exp (-b j * u) * -b j) / (1 - Real.exp (-b j * u)) := by
      have hden : Real.exp (b j * u) - 1 ≠ 0 := by
        have hgt : 0 < b j * u := mul_pos (hb j) hu
        linarith [Real.one_lt_exp_iff.mpr hgt]
      rw [div_eq_div_iff hden hpos]
      have hmul : Real.exp (-b j * u) * Real.exp (b j * u) = 1 := by
        rw [← Real.exp_add]
        have : -b j * u + b j * u = 0 := by ring
        rw [this, Real.exp_zero]
      linear_combination -b j * hmul
    rw [heq]
    exact h3
  have heq_tot : odds b u - ∑ i, a i = -(∑ i, a i) + odds b u := by ring
  rw [heq_tot]
  exact hlin.add hsum

private lemma odds_strictAntiOn {k : ℕ} {b : Fin k → ℝ} (hb : ∀ j, 0 < b j) (hk : 0 < k) :
    StrictAntiOn (odds b) (Set.Ioi 0) := by
  intro u hu v hv huv
  unfold odds
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
  have hbj : 0 < b j := hb j
  have h1 : 0 < Real.exp (b j * u) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (mul_pos hbj hu)]
  have h2 : Real.exp (b j * u) - 1 < Real.exp (b j * v) - 1 := by
    have : b j * u < b j * v := mul_lt_mul_of_pos_left huv hbj
    linarith [Real.exp_lt_exp.mpr this]
  exact div_lt_div_of_pos_left hbj h1 h2

private lemma odds_continuousOn {k : ℕ} {b : Fin k → ℝ} (hb : ∀ j, 0 < b j) :
    ContinuousOn (odds b) (Set.Ioi 0) := by
  unfold odds
  refine continuousOn_finset_sum _ fun j _ => ?_
  refine ContinuousOn.div continuousOn_const ?_ ?_
  · exact (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)).sub continuousOn_const
  · intro u hu
    have : 0 < b j * u := mul_pos (hb j) hu
    linarith [Real.one_lt_exp_iff.mpr this]

private lemma odds_exists_gt {k : ℕ} {b : Fin k → ℝ} (hb : ∀ j, 0 < b j) (hk : 0 < k)
    (M : ℝ) : ∃ u : ℝ, 0 < u ∧ M < odds b u := by
  let j0 : Fin k := ⟨0, hk⟩
  have hbj0 : 0 < b j0 := hb j0
  -- Choose u > 0 small enough that b j0 * u ≤ 1 and 1 / (2 * u) > M
  let u : ℝ := min (1 / b j0) (1 / (2 * (max M 0 + 1)))
  have hu : 0 < u := by
    apply lt_min
    · positivity
    · have : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
      positivity
  refine ⟨u, hu, ?_⟩
  have hbu_le : b j0 * u ≤ 1 := by
    calc b j0 * u ≤ b j0 * (1 / b j0) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hbj0.le
      _ = 1 := by field_simp
  have hexp_le : Real.exp (b j0 * u) - 1 ≤ 2 * (b j0 * u) := by
    -- For 0 ≤ x ≤ 1, exp x ≤ 1 + 2 * x
    have hx0 : 0 ≤ b j0 * u := mul_nonneg hbj0.le hu.le
    have h1 := Real.exp_bound (x := b j0 * u) (n := 2) (by rw [abs_of_nonneg hx0]; exact hbu_le) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h1
    rw [abs_le] at h1
    have hsq : (b j0 * u) ^ 2 ≤ b j0 * u := by nlinarith
    have habs : |b j0 * u| ^ 2 = (b j0 * u) ^ 2 := by rw [abs_of_nonneg hx0]
    rw [habs] at h1
    linarith [h1.2]
  have hterm : 1 / (2 * u) ≤ b j0 / (Real.exp (b j0 * u) - 1) := by
    have hden1 : 0 < Real.exp (b j0 * u) - 1 := by
      linarith [Real.one_lt_exp_iff.mpr (mul_pos hbj0 hu)]
    have hden2 : 0 < 2 * u := by positivity
    rw [div_le_div_iff₀ hden2 hden1]
    nlinarith
  have hsum_ge : b j0 / (Real.exp (b j0 * u) - 1) ≤ odds b u := by
    unfold odds
    refine Finset.single_le_sum (f := fun j => b j / (Real.exp (b j * u) - 1)) ?_ (Finset.mem_univ j0)
    intro j _
    have hden : 0 < Real.exp (b j * u) - 1 := by
      linarith [Real.one_lt_exp_iff.mpr (mul_pos (hb j) hu)]
    exact div_nonneg (hb j).le hden.le
  have hM : M < 1 / (2 * u) := by
    have hu_le : u ≤ 1 / (2 * (max M 0 + 1)) := min_le_right _ _
    have hpos : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
    have h1 : max M 0 + 1 ≤ 1 / (2 * u) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : 2 * u ≤ 1 / (max M 0 + 1) := by
        calc 2 * u ≤ 2 * (1 / (2 * (max M 0 + 1))) := by linarith
          _ = 1 / (max M 0 + 1) := by field_simp
      calc (max M 0 + 1) * (2 * u) ≤ (max M 0 + 1) * (1 / (max M 0 + 1)) :=
            mul_le_mul_of_nonneg_left h2 hpos.le
        _ = 1 := by field_simp
    linarith [le_max_left M 0]
  linarith

private lemma odds_exists_lt {k : ℕ} {b : Fin k → ℝ} (hb : ∀ j, 0 < b j)
    {M : ℝ} (hM : 0 < M) : ∃ u : ℝ, 0 < u ∧ odds b u < M := by
  let u : ℝ := ((k : ℝ) + 1) / M
  have hu : 0 < u := by positivity
  refine ⟨u, hu, ?_⟩
  have hbound : odds b u ≤ (k : ℝ) / u := by
    unfold odds
    calc ∑ j : Fin k, b j / (Real.exp (b j * u) - 1)
        ≤ ∑ _j : Fin k, 1 / u := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 : b j * u ≤ Real.exp (b j * u) - 1 := by
            linarith [Real.add_one_le_exp (b j * u)]
          have hbj : 0 < b j := hb j
          have hden : 0 < Real.exp (b j * u) - 1 := by
            linarith [Real.one_lt_exp_iff.mpr (mul_pos hbj hu)]
          rw [div_le_div_iff₀ hden hu]
          nlinarith
      _ = (k : ℝ) / u := by
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hlt : (k : ℝ) / u < M := by
    rw [div_lt_iff₀ hu]
    have : M * u = (k : ℝ) + 1 := by
      dsimp only [u]; field_simp
    linarith
  linarith

private lemma maximizes_of_root {m k : ℕ} {a : Fin m → ℝ} {b : Fin k → ℝ}
    (hb : ∀ j, 0 < b j) (hk : 0 < k) {u : ℝ} (hu : 0 < u) (hroot : odds b u = ∑ i, a i) :
    Maximizes (likelihood a b) u⁻¹ := by
  refine ⟨inv_pos.mpr hu, fun t ht => ?_⟩
  have hanti := odds_strictAntiOn hb hk
  let v : ℝ := t⁻¹
  have hv : 0 < v := inv_pos.mpr ht
  have hvt : v⁻¹ = t := inv_inv t
  rw [← hvt, ← exp_logLik a b hb hv, ← exp_logLik a b hb hu]
  apply Real.exp_le_exp.mpr
  have hcont : ContinuousOn (logLik a b) (Set.Ioi 0) := fun x hx =>
    (hasDerivAt_logLik a b hb hx).continuousAt.continuousWithinAt
  rcases lt_trichotomy v u with hvu | rfl | huv
  · have hmono : MonotoneOn (logLik a b) (Set.Icc v u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc v u) ?_ ?_ ?_
      · exact hcont.mono (fun x hx => lt_of_lt_of_le hv hx.1)
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := lt_trans hv hx.1
        exact (hasDerivAt_logLik a b hb hx0).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := lt_trans hv hx.1
        rw [(hasDerivAt_logLik a b hb hx0).deriv]
        have hgt : odds b u < odds b x := hanti hx0 hu hx.2
        linarith
    exact hmono (Set.left_mem_Icc.mpr hvu.le) (Set.right_mem_Icc.mpr hvu.le) hvu.le
  · exact le_rfl
  · have hantiL : AntitoneOn (logLik a b) (Set.Icc u v) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u v) ?_ ?_ ?_
      · exact hcont.mono (fun x hx => lt_of_lt_of_le hu hx.1)
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := lt_trans hu hx.1
        exact (hasDerivAt_logLik a b hb hx0).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := lt_trans hu hx.1
        rw [(hasDerivAt_logLik a b hb hx0).deriv]
        have hlt : odds b x < odds b u := hanti hu hx0 hx.1
        linarith
    exact hantiL (Set.left_mem_Icc.mpr huv.le) (Set.right_mem_Icc.mpr huv.le) huv.le

private theorem main_proof : type_of% @OMA.S_mo_48026.main := by
  intro m k a b ha hb hmk
  have hexists : 0 < m → 0 < k → ∃! u : ℝ,
      0 < u ∧ odds b u = ∑ i, a i ∧ Maximizes (likelihood a b) u⁻¹ := by
    intro hm hk
    have hS : 0 < ∑ i, a i := by
      haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      exact Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
    obtain ⟨u1, hu1, hgt⟩ := odds_exists_gt hb hk (∑ i, a i)
    obtain ⟨u2, hu2, hlt⟩ := odds_exists_lt hb hS
    have hanti := odds_strictAntiOn hb hk
    have hu12 : u1 < u2 := by
      by_contra h
      push_neg at h
      rcases eq_or_lt_of_le h with rfl | h21
      · linarith
      · have := hanti hu2 hu1 h21
        linarith
    have hcont : ContinuousOn (odds b) (Set.Icc u1 u2) :=
      (odds_continuousOn hb).mono (fun x hx => lt_of_lt_of_le hu1 hx.1)
    have hmem : ∑ i, a i ∈ Set.Icc (odds b u2) (odds b u1) := ⟨hlt.le, hgt.le⟩
    obtain ⟨u, huIcc, hu_eq⟩ := intermediate_value_Icc' hu12.le hcont hmem
    have hu0 : 0 < u := lt_of_lt_of_le hu1 huIcc.1
    refine ⟨u, ⟨hu0, hu_eq, maximizes_of_root hb hk hu0 hu_eq⟩, ?_⟩
    rintro v ⟨hv0, hv_eq, _⟩
    rcases lt_trichotomy v u with hlt' | rfl | hgt'
    · exfalso; linarith [hanti hv0 hu0 hlt']
    · rfl
    · exfalso; linarith [hanti hu0 hv0 hgt']
  refine ⟨⟨?_, ?_⟩, hexists⟩
  · rintro ⟨s, hs0, hmax⟩
    refine ⟨?_, ?_⟩
    · by_contra hm0
      have hm : m = 0 := Nat.eq_zero_of_not_pos hm0
      have hk : 0 < k := by omega
      have hle := hmax (s / 2) (by positivity)
      have hgt : likelihood a b s < likelihood a b (s / 2) := by
        unfold likelihood
        have hprod1 : ∀ t : ℝ, (∏ i : Fin m, Real.exp (-a i / t)) = 1 := by
          intro t; subst hm; simp
        rw [hprod1 s, hprod1 (s / 2), one_mul, one_mul]
        haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
        refine Finset.prod_lt_prod_of_nonempty ?_ ?_ Finset.univ_nonempty
        · intro j _
          have h1 : -b j / s < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr (hb j)) hs0
          linarith [Real.exp_lt_one_iff.mpr h1]
        · intro j _
          have hbj := hb j
          have hlt' : -b j / (s / 2) < -b j / s := by
            rw [div_div_eq_mul_div, div_lt_div_iff_of_pos_right hs0]
            linarith
          linarith [Real.exp_lt_exp.mpr hlt']
      linarith
    · by_contra hk0
      have hk : k = 0 := Nat.eq_zero_of_not_pos hk0
      have hm : 0 < m := by omega
      have hle := hmax (2 * s) (by positivity)
      have hgt : likelihood a b s < likelihood a b (2 * s) := by
        unfold likelihood
        have hprod2 : ∀ t : ℝ, (∏ j : Fin k, (1 - Real.exp (-b j / t))) = 1 := by
          intro t; subst hk; simp
        rw [hprod2 s, hprod2 (2 * s), mul_one, mul_one]
        haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        refine Finset.prod_lt_prod_of_nonempty ?_ ?_ Finset.univ_nonempty
        · intro i _; exact Real.exp_pos _
        · intro i _
          have hai := ha i
          have hlt' : -a i / s < -a i / (2 * s) := by
            rw [div_lt_div_iff₀ hs0 (by positivity)]
            nlinarith
          exact Real.exp_lt_exp.mpr hlt'
      linarith
  · rintro ⟨hm, hk⟩
    obtain ⟨u, ⟨_, _, hmax⟩, _⟩ := hexists hm hk
    exact ⟨u⁻¹, hmax⟩

end OMA.S_mo_48026

theorem OMA.solution : type_of% @OMA.S_mo_48026.main :=
  OMA.S_mo_48026.main_proof
