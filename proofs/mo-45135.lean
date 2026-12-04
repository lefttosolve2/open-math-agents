import OMAStatements.S_mo_45135

namespace OMA.P_mo_45135

open OMA.S_mo_45135 Polynomial Filter

theorem solution : type_of% @OMA.S_mo_45135.main := by
  rintro ⟨F, p, hdeg, hconj, hnofix⟩
  have hbij : Function.Bijective (fun x : ℝ => p.eval x) := by
    have hfun : (fun x : ℝ => p.eval x) = fun x => F (1 + F.symm x) := funext hconj
    rw [hfun]
    have hadd : Function.Bijective (fun y : ℝ => 1 + y) :=
      ⟨fun a b h => add_left_cancel h, fun y => ⟨y - 1, by ring⟩⟩
    exact F.bijective.comp (hadd.comp F.symm.bijective)
  have hdeg_pos_of_nat : ∀ q : ℝ[X], 0 < q.natDegree → 0 < q.degree := fun q hq => by
    have hq_ne : q ≠ 0 := fun h => by rw [h, natDegree_zero] at hq; omega
    rw [degree_eq_natDegree hq_ne]
    exact_mod_cast hq
  have hcomp_neg : ∀ q : ℝ[X],
      (q.comp (-X)).natDegree = q.natDegree ∧
      (q.comp (-X)).leadingCoeff = q.leadingCoeff * (-1 : ℝ) ^ q.natDegree := by
    intro q
    have hneg_deg : (-X : ℝ[X]).natDegree = 1 := by simp
    have hneg_lc : (-X : ℝ[X]).leadingCoeff = -1 := by simp
    constructor
    · rw [natDegree_comp, hneg_deg, mul_one]
    · rw [leadingCoeff_comp (by rw [hneg_deg]; omega), hneg_lc]
  rcases Nat.even_or_odd p.natDegree with heven | hodd
  · -- Even degree ≥ 2: p is not injective (or tends to same ∞ at ±∞)!
    have hp_ne : p ≠ 0 := fun h => by rw [h, natDegree_zero] at hdeg; omega
    have hlc_ne : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp_ne
    have hlim_pos : ∀ (q : ℝ[X]), 2 ≤ q.natDegree → Even q.natDegree → 0 < q.leadingCoeff →
        ¬ Function.Surjective (fun x : ℝ => q.eval x) := by
      intro q hqdeg hqeven hqlc hsurj
      have htop : Tendsto (fun x : ℝ => q.eval x) atTop atTop :=
        Polynomial.tendsto_atTop_of_leadingCoeff_nonneg q (hdeg_pos_of_nat q (by omega)) hqlc.le
      have hbot : Tendsto (fun x : ℝ => q.eval x) atBot atTop := by
        let r : ℝ[X] := q.comp (-X)
        have ⟨hr_deg, hr_lc⟩ := hcomp_neg q
        have hr_lc_pos : 0 < r.leadingCoeff := by
          rw [hr_lc, hqeven.neg_one_pow, mul_one]; exact hqlc
        have hr_top : Tendsto (fun y : ℝ => r.eval y) atTop atTop :=
          Polynomial.tendsto_atTop_of_leadingCoeff_nonneg r
            (hdeg_pos_of_nat r (by rw [hr_deg]; omega)) hr_lc_pos.le
        have hcomp_lim : Tendsto (fun x : ℝ => r.eval (-x)) atBot atTop :=
          hr_top.comp tendsto_neg_atBot_atTop
        refine hcomp_lim.congr fun x => ?_
        simp [r, eval_comp]
      -- Pick M > 0 so q(x) ≥ 0 for |x| ≥ M
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (htop.eventually_ge_atTop 0)
      obtain ⟨M₂, hM₂⟩ := eventually_atBot.mp (hbot.eventually_ge_atTop 0)
      let M : ℝ := max (max M₁ (-M₂)) 1
      have hbdd : BddBelow (q.eval '' Set.Icc (-M) M) :=
        (isCompact_Icc.image q.continuous).bddBelow
      obtain ⟨B, hB⟩ := hbdd
      obtain ⟨x₀, hx₀⟩ := hsurj (min B 0 - 1)
      by_cases hx : x₀ ∈ Set.Icc (-M) M
      · have hle : B ≤ q.eval x₀ := hB ⟨x₀, hx, rfl⟩
        linarith [min_le_left B 0]
      · simp only [Set.mem_Icc, not_and_or, not_le] at hx
        rcases hx with hlt | hgt
        · have hle2 : x₀ ≤ M₂ := by
            have : -M₂ ≤ M := (le_max_right M₁ (-M₂)).trans (le_max_left _ _)
            linarith
          have h0 : 0 ≤ q.eval x₀ := hM₂ x₀ hle2
          linarith [min_le_right B 0]
        · have hge1 : M₁ ≤ x₀ := by
            have : M₁ ≤ M := (le_max_left M₁ (-M₂)).trans (le_max_left _ _)
            linarith
          have h0 : 0 ≤ q.eval x₀ := hM₁ x₀ hge1
          linarith [min_le_right B 0]
    rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
    · have hsurj_neg : Function.Surjective (fun x : ℝ => (-p).eval x) := fun y => by
        obtain ⟨x, hx⟩ := hbij.2 (-y)
        exact ⟨x, by simp [hx]⟩
      have hlc_neg : 0 < (-p).leadingCoeff := by
        rw [leadingCoeff_neg]; linarith
      exact hlim_pos (-p) (by rwa [natDegree_neg]) (by rwa [natDegree_neg]) hlc_neg hsurj_neg
    · exact hlim_pos p hdeg heven hpos hbij.2
  · -- Odd degree ≥ 3: q = p - X has odd degree ≥ 3, hence has a real root by IVT!
    let q : ℝ[X] := p - X
    have hq_deg : q.natDegree = p.natDegree := by
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      rw [natDegree_X]; omega
    have hq_odd : Odd q.natDegree := hq_deg ▸ hodd
    have hq_ne : q ≠ 0 := fun h => by rw [h, natDegree_zero] at hq_deg; omega
    have hroot_of_pos : ∀ r : ℝ[X], 0 < r.natDegree → Odd r.natDegree → 0 < r.leadingCoeff →
        ∃ x₀ : ℝ, r.eval x₀ = 0 := by
      intro r hrdeg hrodd hrlc
      have htop : Tendsto (fun x : ℝ => r.eval x) atTop atTop :=
        Polynomial.tendsto_atTop_of_leadingCoeff_nonneg r (hdeg_pos_of_nat r hrdeg) hrlc.le
      have hbot : Tendsto (fun x : ℝ => (-r).eval x) atBot atTop := by
        let s : ℝ[X] := (-r).comp (-X)
        have ⟨hs_deg, hs_lc⟩ := hcomp_neg (-r)
        have hs_lc_pos : 0 < s.leadingCoeff := by
          rw [hs_lc, natDegree_neg, leadingCoeff_neg, hrodd.neg_one_pow]
          linarith
        have hs_top : Tendsto (fun y : ℝ => s.eval y) atTop atTop :=
          Polynomial.tendsto_atTop_of_leadingCoeff_nonneg s
            (hdeg_pos_of_nat s (by rw [hs_deg, natDegree_neg]; exact hrdeg)) hs_lc_pos.le
        refine (hs_top.comp tendsto_neg_atBot_atTop).congr fun x => ?_
        simp [s, eval_comp]
      obtain ⟨b, hb⟩ := eventually_atTop.mp (htop.eventually_ge_atTop 0)
      obtain ⟨a, ha⟩ := eventually_atBot.mp (hbot.eventually_ge_atTop 0)
      let M : ℝ := max (max |a| |b|) 1
      have hM_ge_b : b ≤ M := (le_abs_self b).trans ((le_max_right _ _).trans (le_max_left _ _))
      have hM_le_a : -M ≤ a := by
        have : -a ≤ |a| := neg_le_abs a
        have : |a| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
        linarith
      have hfa : r.eval (-M) ≤ 0 := by
        have := ha (-M) hM_le_a
        simp only [eval_neg] at this
        linarith
      have hfb : 0 ≤ r.eval M := hb M hM_ge_b
      have h0_mem : (0 : ℝ) ∈ Set.Icc (r.eval (-M)) (r.eval M) := ⟨hfa, hfb⟩
      obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc (by linarith [le_max_right (max |a| |b|) 1] : -M ≤ M)
        r.continuous.continuousOn h0_mem
      exact ⟨x₀, hx₀⟩
    have hq_lc_ne : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq_ne
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, q.eval x₀ = 0 := by
      rcases lt_or_gt_of_ne hq_lc_ne with hneg | hpos
      · obtain ⟨x₀, hx₀⟩ := hroot_of_pos (-q) (by rw [natDegree_neg]; omega)
          (by rwa [natDegree_neg]) (by rw [leadingCoeff_neg]; linarith)
        exact ⟨x₀, by simpa using hx₀⟩
      · exact hroot_of_pos q (by omega) hq_odd hpos
    simp only [q, eval_sub, eval_X, sub_eq_zero] at hx₀
    exact hnofix x₀ hx₀

end OMA.P_mo_45135

theorem OMA.solution : type_of% @OMA.S_mo_45135.main :=
  OMA.P_mo_45135.solution
