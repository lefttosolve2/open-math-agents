import OMAStatements.S_mo_424644
import Mathlib

open Set Filter Topology
open scoped unitInterval BigOperators

namespace OMA_mo_424644

/-- For every degree bound `d`, there exists `C > 0` such that every real polynomial `p`
of degree at most `d` bounded by `B` on `[0, 1]` satisfies `|p(x) - p(0)| ≤ C * B * x`
for all `x ∈ [0, 1]`. -/
private lemma exists_poly_lip_zero (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Polynomial ℝ), p.natDegree ≤ d →
      ∀ B : ℝ, 0 ≤ B → (∀ x ∈ Set.Icc (0 : ℝ) 1, |p.eval x| ≤ B) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.eval x - p.eval 0| ≤ C * B * x := by
  let t : Fin (d + 1) → ℝ := fun j => (j : ℝ) / (d + 1 : ℝ)
  have ht_inj : Function.Injective t := by
    intro i j hij
    have hd : (d + 1 : ℝ) ≠ 0 := by positivity
    have h1 : (i : ℝ) = (j : ℝ) := by
      dsimp [t] at hij
      exact (div_left_inj' hd).mp hij
    exact Fin.ext (Nat.cast_injective h1)
  have ht_mem : ∀ j : Fin (d + 1), t j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    have : (j : ℕ) ≤ d := Nat.lt_succ_iff.mp j.2
    exact_mod_cast (by omega : (j : ℕ) ≤ d + 1)
  let L : Fin (d + 1) → Polynomial ℝ := fun j =>
    ∏ i ∈ Finset.univ.erase j,
      Polynomial.C ((t j - t i)⁻¹) * (Polynomial.X - Polynomial.C (t i))
  have hL_deg : ∀ j, (L j).natDegree ≤ d := by
    intro j
    calc (L j).natDegree ≤ ∑ i ∈ Finset.univ.erase j,
            (Polynomial.C ((t j - t i)⁻¹) * (Polynomial.X - Polynomial.C (t i))).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _i ∈ Finset.univ.erase j, 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc (Polynomial.C ((t j - t i)⁻¹) * (Polynomial.X - Polynomial.C (t i))).natDegree
              ≤ (Polynomial.C ((t j - t i)⁻¹)).natDegree + (Polynomial.X - Polynomial.C (t i)).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 0 + 1 := by
                rw [Polynomial.natDegree_C, Polynomial.natDegree_X_sub_C]
            _ = 1 := by omega
      _ = (Finset.univ.erase j).card := by simp
      _ = d := by simp [Finset.card_erase_of_mem]
  have hL_self : ∀ j, (L j).eval (t j) = 1 := by
    intro j
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.prod_eq_one fun i hi => ?_
    have hne : t j - t i ≠ 0 := sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hi).1 (ht_inj h.symm))
    exact inv_mul_cancel₀ hne
  have hL_other : ∀ j k, k ≠ j → (L j).eval (t k) = 0 := by
    intro j k hkj
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩) ?_
    simp
  -- For each j, L j - C ((L j).eval 0) = X * Q j, and Q j is bounded on [0, 1]
  have hQ_ex : ∀ j : Fin (d + 1), ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |(L j).eval x - (L j).eval 0| ≤ M * x := by
    intro j
    have hroot : Polynomial.IsRoot (L j - Polynomial.C ((L j).eval 0)) 0 := by
      simp [Polynomial.IsRoot]
    have hdvd : Polynomial.X ∣ (L j - Polynomial.C ((L j).eval 0)) := by
      simpa using Polynomial.dvd_iff_isRoot.mpr hroot
    obtain ⟨Q, hQ⟩ := hdvd
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := fun x : ℝ => Q.eval x) Q.continuous.continuousOn
    refine ⟨max M0 0, le_max_right _ _, fun x hx => ?_⟩
    have heval : (L j).eval x - (L j).eval 0 = x * Q.eval x := by
      have := congrArg (fun r => r.eval x) hQ
      simpa using this
    rw [heval, abs_mul, abs_of_nonneg hx.1, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM0 x hx).trans (le_max_left _ _)) hx.1
  choose M hM_nonneg hM_bound using hQ_ex
  refine ⟨∑ j : Fin (d + 1), M j + 1, by
    have : 0 ≤ ∑ j : Fin (d + 1), M j := Finset.sum_nonneg fun j _ => hM_nonneg j
    linarith, ?_⟩
  intro p hp B hB hpB x hx
  -- Prove p = ∑ j, C (p.eval (t j)) * L j
  have hp_eq : p = ∑ j : Fin (d + 1), Polynomial.C (p.eval (t j)) * L j := by
    let q : Polynomial ℝ := p - ∑ j : Fin (d + 1), Polynomial.C (p.eval (t j)) * L j
    have hq_deg : q.natDegree ≤ d := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hp ?_)
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      calc (Polynomial.C (p.eval (t j)) * L j).natDegree
          ≤ (Polynomial.C (p.eval (t j))).natDegree + (L j).natDegree := Polynomial.natDegree_mul_le
        _ = (L j).natDegree := by rw [Polynomial.natDegree_C, zero_add]
        _ ≤ d := hL_deg j
    have hq_zero : ∀ k : Fin (d + 1), q.eval (t k) = 0 := by
      intro k
      simp only [q, Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C]
      rw [Finset.sum_eq_single k]
      · rw [hL_self k, mul_one, sub_self]
      · intro j _ hjk
        rw [hL_other j k hjk.symm, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hq0 : q = 0 := by
      by_contra hq_ne
      have hsub : (Finset.univ.image t) ⊆ q.roots.toFinset := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
        exact hq_zero k
      have hcard1 : (Finset.univ.image t).card = d + 1 := by
        rw [Finset.card_image_of_injective _ ht_inj, Finset.card_fin]
      have hcard2 : (Finset.univ.image t).card ≤ q.roots.card := by
        calc (Finset.univ.image t).card ≤ q.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ q.roots.card := Multiset.toFinset_card_le _
      have hcard3 : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
      omega
    exact sub_eq_zero.mp hq0
  have hdiff : p.eval x - p.eval 0 =
      ∑ j : Fin (d + 1), p.eval (t j) * ((L j).eval x - (L j).eval 0) := by
    conv_lhs => rw [hp_eq]
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hdiff]
  calc |∑ j : Fin (d + 1), p.eval (t j) * ((L j).eval x - (L j).eval 0)|
      ≤ ∑ j : Fin (d + 1), |p.eval (t j) * ((L j).eval x - (L j).eval 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (d + 1), B * (M j * x) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hpB (t j) (ht_mem j)) (hM_bound j x hx) (abs_nonneg _) hB
    _ = (∑ j : Fin (d + 1), M j) * B * x := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ (∑ j : Fin (d + 1), M j + 1) * B * x := by
        have hBx : 0 ≤ B * x := mul_nonneg hB hx.1
        nlinarith

/-- Telescoping weights `w m = 1/(m+1) - 1/(m+2)`. -/
private noncomputable def w (m : ℕ) : ℝ := 1 / (m + 1 : ℝ) - 1 / (m + 2 : ℝ)

private lemma w_pos (m : ℕ) : 0 < w m := by
  dsimp [w]
  have h1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have h2 : (m + 1 : ℝ) < (m + 2 : ℝ) := by linarith
  have := one_div_lt_one_div_of_lt h1 h2
  linarith

private lemma hasSum_w_shift (n : ℕ) : HasSum (fun j : ℕ => w (n + j)) (1 / (n + 1 : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => (w_pos (n + j)).le)]
  have hsum : ∀ N : ℕ, ∑ j ∈ Finset.range N, w (n + j) = 1 / (n + 1 : ℝ) - 1 / (n + N + 1 : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [w]
      push_cast
      ring
  simp_rw [hsum]
  have h0 : Tendsto (fun N : ℕ => 1 / ((n : ℝ) + (N : ℝ) + 1)) atTop (nhds 0) := by
    have hinf : Tendsto (fun N : ℕ => (n : ℝ) + (N : ℝ) + 1) atTop atTop := by
      refine Filter.tendsto_atTop_add_const_right _ 1 ?_
      exact Filter.tendsto_atTop_add_const_left _ (n : ℝ) tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hinf
  simpa using tendsto_const_nhds.sub h0

private lemma summable_w : Summable w := by
  simpa using (hasSum_w_shift 0).summable

private lemma tsum_w : ∑' m : ℕ, w m = 1 := by
  simpa using (hasSum_w_shift 0).tsum_eq

/-- A strictly increasing function on `I = [0, 1]` has local extrema only possibly at `0` and `1`. -/
private lemma finite_localExtr_of_strictMono (f : C(I, ℝ)) (hf : StrictMono f) :
    {x : I | IsLocalExtr f x}.Finite := by
  have hsub : {x : I | IsLocalExtr f x} ⊆ ({0, 1} : Set I) := by
    intro x hx
    by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    have hx0 : (0 : ℝ) < (x : ℝ) := lt_of_le_of_ne x.2.1 (fun h => hnot.1 (Subtype.ext h.symm))
    have hx1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 (fun h => hnot.2 (Subtype.ext h))
    rcases hx with hmin | hmax
    · -- x cannot be a local min: pick y < x arbitrarily close to x
      change ∀ᶠ y in 𝓝 x, f x ≤ f y at hmin
      rw [Filter.Eventually, Metric.mem_nhds_iff] at hmin
      obtain ⟨ε, hε, hball⟩ := hmin
      let δ : ℝ := min (ε / 2) ((x : ℝ) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hx0)
      let y : I := ⟨(x : ℝ) - δ, ⟨by linarith [min_le_right (ε / 2) ((x : ℝ) / 2)],
        by linarith [x.2.2]⟩⟩
      have hy_ball : y ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have : (y : ℝ) - (x : ℝ) = -δ := by simp [y]
        rw [this, abs_neg, abs_of_pos hδ_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      have hle : f x ≤ f y := hball hy_ball
      have hlt : f y < f x := hf (show y < x by exact Subtype.mk_lt_mk.mpr (by linarith))
      linarith
    · -- x cannot be a local max: pick y > x arbitrarily close to x
      change ∀ᶠ y in 𝓝 x, f y ≤ f x at hmax
      rw [Filter.Eventually, Metric.mem_nhds_iff] at hmax
      obtain ⟨ε, hε, hball⟩ := hmax
      let δ : ℝ := min (ε / 2) ((1 - (x : ℝ)) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hx1))
      let y : I := ⟨(x : ℝ) + δ, ⟨by linarith [x.2.1],
        by linarith [min_le_right (ε / 2) ((1 - (x : ℝ)) / 2)]⟩⟩
      have hy_ball : y ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have : (y : ℝ) - (x : ℝ) = δ := by simp [y]
        rw [this, abs_of_pos hδ_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      have hle : f y ≤ f x := hball hy_ball
      have hlt : f x < f y := hf (show x < y by exact Subtype.mk_lt_mk.mpr (by linarith))
      linarith
  exact (Set.finite_singleton (1 : I) |>.insert 0).subset hsub

end OMA_mo_424644

theorem OMA.solution : type_of% @OMA.S_mo_424644.main := by
  intro k
  choose C hC_pos hC_lip using OMA_mo_424644.exists_poly_lip_zero
  -- Define an antitone sequence r : ℕ → ℝ with 0 < r n ≤ 1 and r n < 1 / (13 * n * C (k n))
  let step : ℕ → ℝ → ℝ := fun n prev =>
    min prev (1 / (13 * (n + 1 : ℝ) * C (k (n + 1)) + 1))
  let r : ℕ → ℝ := Nat.rec (1 : ℝ) step
  have hr_pos : ∀ n, 0 < r n := by
    intro n
    induction n with
    | zero => norm_num [r]
    | succ n ih =>
      dsimp [r, step]
      refine lt_min ih ?_
      have h1 : 0 < C (k (n + 1)) := hC_pos (k (n + 1))
      positivity
  have hr_anti : Antitone r := by
    refine antitone_nat_of_succ_le fun n => ?_
    exact min_le_left _ _
  have hr_le1 : ∀ n, r n ≤ 1 := fun n => hr_anti (Nat.zero_le n)
  have hr_small : ∀ n : ℕ, 1 ≤ n → r n < 1 / (13 * (n : ℝ) * C (k n)) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hle : r (m + 1) ≤ 1 / (13 * (m + 1 : ℝ) * C (k (m + 1)) + 1) := min_le_right _ _
    have hpos : 0 < 13 * ((m + 1 : ℕ) : ℝ) * C (k (m + 1)) := by
      have := hC_pos (k (m + 1))
      positivity
    have hlt : 1 / (13 * (m + 1 : ℝ) * C (k (m + 1)) + 1) <
        1 / (13 * ((m + 1 : ℕ) : ℝ) * C (k (m + 1))) := by
      push_cast
      exact one_div_lt_one_div_of_lt (by push_cast at hpos; exact hpos) (by linarith)
    exact lt_of_le_of_lt hle hlt
  -- Define f(x) = 12 * ∑' m, w m * (x / (x + r m))
  let term : ℕ → I → ℝ := fun m x => OMA_mo_424644.w m * ((x : ℝ) / ((x : ℝ) + r m))
  have hterm_cont : ∀ m, Continuous (term m) := by
    intro m
    refine continuous_const.mul (continuous_subtype_val.div (continuous_subtype_val.add continuous_const) ?_)
    intro x
    linarith [x.2.1, hr_pos m]
  have hterm_bound : ∀ m (x : I), ‖term m x‖ ≤ OMA_mo_424644.w m := by
    intro m x
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · have hfrac : (x : ℝ) / ((x : ℝ) + r m) ≤ 1 := by
        rw [div_le_one (by linarith [x.2.1, hr_pos m])]
        linarith [hr_pos m]
      exact mul_le_of_le_one_right (OMA_mo_424644.w_pos m).le hfrac
    · exact mul_nonneg (OMA_mo_424644.w_pos m).le
        (div_nonneg x.2.1 (by linarith [x.2.1, hr_pos m]))
  have hterm_summable : ∀ x : I, Summable (fun m => term m x) := fun x =>
    Summable.of_norm_bounded OMA_mo_424644.summable_w (fun m => hterm_bound m x)
  let f : C(I, ℝ) :=
    ⟨fun x => 12 * ∑' m : ℕ, term m x,
      continuous_const.mul (continuous_tsum hterm_cont OMA_mo_424644.summable_w hterm_bound)⟩
  have hf_strictMono : StrictMono f := by
    intro x y hxy
    have hxy' : (x : ℝ) < (y : ℝ) := hxy
    have hlt_term : ∀ m, term m x < term m y := by
      intro m
      dsimp [term]
      refine mul_lt_mul_of_pos_left ?_ (OMA_mo_424644.w_pos m)
      have hx_den : 0 < (x : ℝ) + r m := by linarith [x.2.1, hr_pos m]
      have hy_den : 0 < (y : ℝ) + r m := by linarith [y.2.1, hr_pos m]
      rw [div_lt_div_iff₀ hx_den hy_den]
      nlinarith [hr_pos m]
    have htsum_lt : ∑' m : ℕ, term m x < ∑' m : ℕ, term m y :=
      Summable.tsum_lt_tsum (i := 0) (fun m => (hlt_term m).le) (hlt_term 0)
        (hterm_summable x) (hterm_summable y)
    dsimp [f]
    linarith
  have hf0 : f 0 = 0 := by
    have : ∀ m, term m 0 = 0 := fun m => by simp [term]
    simp [f, this]
  have hf_norm : ‖f‖ ≤ 12 := by
    rw [ContinuousMap.norm_le f (by norm_num)]
    intro x
    dsimp [f]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
    have hts : |∑' m : ℕ, term m x| ≤ 1 := by
      have hnn : ∀ m, 0 ≤ term m x := fun m =>
        mul_nonneg (OMA_mo_424644.w_pos m).le (div_nonneg x.2.1 (by linarith [x.2.1, hr_pos m]))
      rw [abs_of_nonneg (tsum_nonneg hnn)]
      calc ∑' m : ℕ, term m x
          ≤ ∑' m : ℕ, OMA_mo_424644.w m :=
            (hterm_summable x).tsum_le_tsum (fun m => by
              have hb := hterm_bound m x
              rw [Real.norm_eq_abs, abs_of_nonneg (hnn m)] at hb
              exact hb) OMA_mo_424644.summable_w
        _ = 1 := OMA_mo_424644.tsum_w
    linarith
  refine ⟨f, OMA_mo_424644.finite_localExtr_of_strictMono f hf_strictMono, 1, ?_⟩
  intro n hn p hdist
  by_contra hlt_deg
  have hdeg : p.natDegree ≤ k n := le_of_lt (Nat.lt_of_not_ge hlt_deg)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Bound |p(x)| ≤ 13 on [0, 1]
  have hp_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.eval x| ≤ 13 := by
    intro x hx
    let xi : I := ⟨x, hx⟩
    have hdiff_x : |f xi - p.eval x| < 1 / (n : ℝ) := by
      have h1 : ‖(f - p.toContinuousMapOn (Set.Icc 0 1)) xi‖ ≤
          ‖f - p.toContinuousMapOn (Set.Icc 0 1)‖ := ContinuousMap.norm_coe_le_norm _ xi
      have h2 : ‖(f - p.toContinuousMapOn (Set.Icc 0 1)) xi‖ = |f xi - p.eval x| := by
        simp [Real.norm_eq_abs, xi]
      linarith
    have hfx : |f xi| ≤ 12 := by
      have := ContinuousMap.norm_coe_le_norm f xi
      rw [Real.norm_eq_abs] at this
      linarith
    have h1n : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast hn
    have htri : |p.eval x| ≤ |f xi| + |f xi - p.eval x| := by
      have := abs_sub_abs_le_abs_sub (p.eval x) (f xi)
      rw [abs_sub_comm] at this
      linarith
    linarith
  -- Lower bound f(r n) ≥ 6 / (n + 1) ≥ 3 / n
  let xn : I := ⟨r n, ⟨(hr_pos n).le, hr_le1 n⟩⟩
  have hfxn_ge : 3 / (n : ℝ) ≤ f xn := by
    have htail : ∑' j : ℕ, (OMA_mo_424644.w (n + j) / 2) ≤ ∑' m : ℕ, term m xn := by
      have hsum_tail : Summable (fun j : ℕ => OMA_mo_424644.w (n + j) / 2) :=
        ((OMA_mo_424644.hasSum_w_shift n).summable).div_const 2
      have hsum_shift : Summable (fun j : ℕ => term (n + j) xn) :=
        (hterm_summable xn).comp_injective (add_right_injective n)
      have h1 : ∑' j : ℕ, (OMA_mo_424644.w (n + j) / 2) ≤ ∑' j : ℕ, term (n + j) xn := by
        refine hsum_tail.tsum_le_tsum (fun j => ?_) hsum_shift
        dsimp [term, xn]
        have hrm : r (n + j) ≤ r n := hr_anti (Nat.le_add_right n j)
        have hhalf : (1 / 2 : ℝ) ≤ r n / (r n + r (n + j)) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith [hr_pos n, hr_pos (n + j)])]
          linarith
        have hw : 0 ≤ OMA_mo_424644.w (n + j) := (OMA_mo_424644.w_pos _).le
        nlinarith
      have h2 : ∑' j : ℕ, term (n + j) xn ≤ ∑' m : ℕ, term m xn := by
        have hsplit := (hterm_summable xn).sum_add_tsum_nat_add n
        simp_rw [Nat.add_comm _ n] at hsplit
        have hfin_nn : 0 ≤ ∑ i ∈ Finset.range n, term i xn := by
          refine Finset.sum_nonneg fun i _ => ?_
          exact mul_nonneg (OMA_mo_424644.w_pos i).le
            (div_nonneg (hr_pos n).le (by linarith [hr_pos n, hr_pos i]))
        linarith
      exact h1.trans h2
    have htail_val : ∑' j : ℕ, (OMA_mo_424644.w (n + j) / 2) = 1 / (2 * (n + 1 : ℝ)) := by
      rw [tsum_div_const, (OMA_mo_424644.hasSum_w_shift n).tsum_eq]
      field_simp
    rw [htail_val] at htail
    have h6 : 6 / ((n : ℝ) + 1) ≤ f xn := by
      dsimp [f]
      have : 12 * (1 / (2 * ((n : ℝ) + 1))) = 6 / ((n : ℝ) + 1) := by field_simp; ring
      linarith
    have h36 : 3 / (n : ℝ) ≤ 6 / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact h36.trans h6
  -- Upper bound |p(r n) - p(0)| < 1 / n
  have hp_lip : |p.eval (r n) - p.eval 0| < 1 / (n : ℝ) := by
    have h1 := hC_lip (k n) p hdeg 13 (by norm_num) hp_bound (r n) ⟨(hr_pos n).le, hr_le1 n⟩
    have h2 : C (k n) * 13 * r n < 1 / (n : ℝ) := by
      have hr := hr_small n hn
      have hC := hC_pos (k n)
      have hmul : C (k n) * 13 * r n < C (k n) * 13 * (1 / (13 * (n : ℝ) * C (k n))) :=
        mul_lt_mul_of_pos_left hr (by positivity)
      have hsimp : C (k n) * 13 * (1 / (13 * (n : ℝ) * C (k n))) = 1 / (n : ℝ) := by
        field_simp [hn_pos.ne', hC.ne']
      linarith
    exact lt_of_le_of_lt h1 h2
  -- Combine with |f(r n) - p(r n)| < 1/n and |f(0) - p(0)| < 1/n
  have herr_xn : |f xn - p.eval (r n)| < 1 / (n : ℝ) := by
    have h1 := ContinuousMap.norm_coe_le_norm (f - p.toContinuousMapOn (Set.Icc 0 1)) xn
    have h2 : ‖(f - p.toContinuousMapOn (Set.Icc 0 1)) xn‖ = |f xn - p.eval (r n)| := by
      simp [Real.norm_eq_abs, xn]
    linarith
  have herr_0 : |f 0 - p.eval 0| < 1 / (n : ℝ) := by
    have h1 := ContinuousMap.norm_coe_le_norm (f - p.toContinuousMapOn (Set.Icc 0 1)) 0
    have h2 : ‖(f - p.toContinuousMapOn (Set.Icc 0 1)) 0‖ = |f 0 - p.eval 0| := by
      simp [Real.norm_eq_abs]
    linarith
  rw [hf0] at herr_0
  have htri : f xn ≤ |f xn - p.eval (r n)| + |p.eval (r n) - p.eval 0| + |0 - p.eval 0| := by
    have h1 : f xn = (f xn - p.eval (r n)) + (p.eval (r n) - p.eval 0) - (0 - p.eval 0) := by ring
    linarith [le_abs_self (f xn - p.eval (r n)), le_abs_self (p.eval (r n) - p.eval 0),
      neg_le_abs (0 - p.eval 0)]
  have hsum3 : 1 / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) = 3 / (n : ℝ) := by ring
  linarith
