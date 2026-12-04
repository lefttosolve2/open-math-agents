import OMAStatements.S_mo_396186

-- Problem: Analogue of Carlson's theorem for poles in the upperhalf plane?
-- Upstream: formal-conjectures statements/mo-396186.lean:0 (declaration OMA.S_mo_396186.main)
-- Credit: @thechendev-tech (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Complex
open scoped Topology BigOperators

namespace MO396186

private noncomputable def term (n : ℕ) (z : ℂ) : ℂ := ((z - (n : ℂ)) ^ 2)⁻¹

private noncomputable def f (z : ℂ) : ℂ := ∑' n : ℕ, term n z

private noncomputable def tail (N : ℕ) (z : ℂ) : ℂ := ∑' n : ℕ, term (n + N) z

private lemma summable_inv_sq_succ : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
  have h : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have h2 := h.comp_injective Nat.succ_injective
  refine h2.congr fun n => ?_
  simp [one_div]

private lemma norm_sub_nat_gt {z₀ z : ℂ} {N : ℕ}
    (hN : ‖z₀‖ + 2 ≤ (N : ℝ)) (hz : z ∈ Metric.ball z₀ 1) (n : ℕ) :
    (n : ℝ) + 1 < ‖z - ((n + N : ℕ) : ℂ)‖ := by
  have hz1 : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hz_norm : ‖z‖ < ‖z₀‖ + 1 := by
    have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - z₀) z₀
    linarith
  have hrev : ‖((n + N : ℕ) : ℂ)‖ - ‖z‖ ≤ ‖z - ((n + N : ℕ) : ℂ)‖ := by
    have := norm_sub_norm_le ((n + N : ℕ) : ℂ) z
    rwa [norm_sub_rev] at this
  have hnat : ‖((n + N : ℕ) : ℂ)‖ = (n : ℝ) + (N : ℝ) := by
    rw [Complex.norm_natCast, Nat.cast_add]
  linarith

private lemma norm_term_tail_le {z₀ z : ℂ} {N : ℕ}
    (hN : ‖z₀‖ + 2 ≤ (N : ℝ)) (hz : z ∈ Metric.ball z₀ 1) (n : ℕ) :
    ‖term (n + N) z‖ ≤ (((n : ℝ) + 1) ^ 2)⁻¹ := by
  have hgt := norm_sub_nat_gt hN hz n
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [term, norm_inv, norm_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le hgt.le 2)

private lemma summable_term (z : ℂ) : Summable (fun n : ℕ => term n z) := by
  let N : ℕ := ⌈‖z‖ + 2⌉₊
  have hN : ‖z‖ + 2 ≤ (N : ℝ) := Nat.le_ceil _
  rw [← summable_nat_add_iff N]
  refine Summable.of_norm_bounded summable_inv_sq_succ fun n => ?_
  exact norm_term_tail_le hN (Metric.mem_ball_self zero_lt_one) n

private lemma f_eq_sum_add_tail (N : ℕ) (z : ℂ) :
    f z = (∑ k ∈ Finset.range N, term k z) + tail N z := by
  simpa [f, tail] using ((summable_term z).sum_add_tsum_nat_add N).symm

private lemma differentiableOn_tail {z₀ : ℂ} {N : ℕ} (hN : ‖z₀‖ + 2 ≤ (N : ℝ)) :
    DifferentiableOn ℂ (tail N) (Metric.ball z₀ 1) := by
  refine differentiableOn_tsum_of_summable_norm summable_inv_sq_succ (fun n => ?_)
    Metric.isOpen_ball (fun n z hz => norm_term_tail_le hN hz n)
  intro z hz
  have hgt := norm_sub_nat_gt hN hz n
  have hne : z - ((n + N : ℕ) : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hgt
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsq : (z - ((n + N : ℕ) : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hd : DifferentiableAt ℂ (fun w : ℂ => ((w - ((n + N : ℕ) : ℂ)) ^ 2)⁻¹) z :=
    (((differentiableAt_id (x := z)).fun_sub (differentiableAt_const _)).pow 2).inv hsq
  exact hd.differentiableWithinAt

private lemma continuousAt_tail {z₀ : ℂ} {N : ℕ} (hN : ‖z₀‖ + 2 ≤ (N : ℝ)) :
    ContinuousAt (tail N) z₀ :=
  ((differentiableOn_tail hN).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).continuousAt

private lemma f_differentiableOn_upper : DifferentiableOn ℂ f OMA.S_mo_396186.upper := by
  intro z₀ hz₀
  let N : ℕ := ⌈‖z₀‖ + 2⌉₊
  have hN : ‖z₀‖ + 2 ≤ (N : ℝ) := Nat.le_ceil _
  have htail : DifferentiableAt ℂ (tail N) z₀ :=
    (differentiableOn_tail hN).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hsum : DifferentiableAt ℂ (fun z => ∑ k ∈ Finset.range N, term k z) z₀ := by
    refine DifferentiableAt.fun_sum fun k _ => ?_
    have hne : z₀ - (k : ℂ) ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      exact hz₀.ne' him
    exact (((differentiableAt_id.sub (differentiableAt_const _)).pow 2).inv (pow_ne_zero 2 hne))
  have hf_eq : f = fun z => (∑ k ∈ Finset.range N, term k z) + tail N z := by
    funext z
    exact f_eq_sum_add_tail N z
  rw [hf_eq]
  exact (hsum.add htail).differentiableWithinAt

private lemma continuousAt_f_of_ne_nat {z₀ : ℂ} (h : ∀ n : ℕ, z₀ ≠ (n : ℂ)) :
    ContinuousAt f z₀ := by
  let N : ℕ := ⌈‖z₀‖ + 2⌉₊
  have hN : ‖z₀‖ + 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hf_eq : f = fun z => (∑ k ∈ Finset.range N, term k z) + tail N z := by
    funext z
    exact f_eq_sum_add_tail N z
  rw [hf_eq]
  refine (tendsto_finsetSum _ fun k _ => ?_).add (continuousAt_tail hN)
  exact (((continuousAt_id.sub continuousAt_const).pow 2).inv₀
    (pow_ne_zero 2 (sub_ne_zero.mpr (h k)))).tendsto

private lemma f_real_ne_zero {x : ℝ} (hx : ∀ n : ℕ, x ≠ (n : ℝ)) : f (x : ℂ) ≠ 0 := by
  intro hzero
  have hre : (f (x : ℂ)).re = 0 := by rw [hzero]; simp
  have hterm_re : ∀ n : ℕ, (term n (x : ℂ)).re = ((x - (n : ℝ)) ^ 2)⁻¹ := by
    intro n
    have heq : term n (x : ℂ) = ((((x - (n : ℝ)) ^ 2)⁻¹ : ℝ) : ℂ) := by
      simp [term]
    rw [heq, Complex.ofReal_re]
  have hsum_re : (f (x : ℂ)).re = ∑' n : ℕ, ((x - (n : ℝ)) ^ 2)⁻¹ := by
    rw [f, Complex.re_tsum (summable_term (x : ℂ))]
    congr 1
    funext n
    exact hterm_re n
  have hsummable_re : Summable (fun n : ℕ => ((x - (n : ℝ)) ^ 2)⁻¹) := by
    have h1 := (summable_term (x : ℂ)).map Complex.reCLM Complex.reCLM.continuous
    refine h1.congr fun n => ?_
    simpa using hterm_re n
  have hpos : 0 < ∑' n : ℕ, ((x - (n : ℝ)) ^ 2)⁻¹ := by
    refine hsummable_re.tsum_pos (fun n => by positivity) 0 ?_
    have hx0 : x - ((0 : ℕ) : ℝ) ≠ 0 := by simpa using hx 0
    exact inv_pos.mpr (sq_pos_of_ne_zero hx0)
  linarith

private lemma neBot_nhdsWithin_upper (x : ℝ) :
    (𝓝[OMA.S_mo_396186.upper] (x : ℂ)).NeBot := by
  let u : ℕ → ℂ := fun n => (x : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I
  have hu_mem : ∀ n : ℕ, u n ∈ OMA.S_mo_396186.upper := by
    intro n
    simp only [Set.mem_ofPred_eq, OMA.S_mo_396186.upper, u, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one, zero_add]
    positivity
  have hu_lim : Tendsto u atTop (𝓝 (x : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul tendsto_const_nhds
    simpa [u] using tendsto_const_nhds.add h2
  have hu_within : Tendsto u atTop (𝓝[OMA.S_mo_396186.upper] (x : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
      (Eventually.of_forall hu_mem)
  exact hu_within.neBot

private lemma norm_cpow_ofReal_of_ne_zero {w : ℂ} (hw : w ≠ 0) (t : ℝ) :
    ‖w ^ (t : ℂ)‖ = ‖w‖ ^ t := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re]
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hw), mul_comm]

private lemma hasOrder_unique {g : ℂ → ℂ} {x t₁ t₂ : ℝ}
    (h1 : OMA.S_mo_396186.hasOrder g x t₁) (h2 : OMA.S_mo_396186.hasOrder g x t₂) :
    t₁ = t₂ := by
  rcases h1 with ⟨b₁, hb₁, hlim₁⟩
  rcases h2 with ⟨b₂, hb₂, hlim₂⟩
  let u : ℕ → ℂ := fun n => (x : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I
  have hu_mem : ∀ n : ℕ, u n ∈ OMA.S_mo_396186.upper := by
    intro n
    simp only [Set.mem_ofPred_eq, OMA.S_mo_396186.upper, u, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one, zero_add]
    positivity
  have hu_within : Tendsto u atTop (𝓝[OMA.S_mo_396186.upper] (x : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u ?_ (Eventually.of_forall hu_mem)
    have h1' : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2' : Tendsto (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1').mul tendsto_const_nhds
    simpa [u] using tendsto_const_nhds.add h2'
  have hL₁ : Tendsto (fun n => ‖g (u n) / (u n - (x : ℂ)) ^ (t₁ : ℂ)‖) atTop (𝓝 ‖b₁‖) :=
    (hlim₁.comp hu_within).norm
  have hL₂ : Tendsto (fun n => ‖g (u n) / (u n - (x : ℂ)) ^ (t₂ : ℂ)‖) atTop (𝓝 ‖b₂‖) :=
    (hlim₂.comp hu_within).norm
  have hdiv : Tendsto
      (fun n => ‖g (u n) / (u n - (x : ℂ)) ^ (t₁ : ℂ)‖ /
        ‖g (u n) / (u n - (x : ℂ)) ^ (t₂ : ℂ)‖)
      atTop (𝓝 (‖b₁‖ / ‖b₂‖)) :=
    hL₁.div hL₂ (norm_ne_zero_iff.mpr hb₂)
  have hne_g : ∀ᶠ n in atTop, g (u n) ≠ 0 := by
    have hpos : ∀ᶠ n in atTop, 0 < ‖g (u n) / (u n - (x : ℂ)) ^ (t₁ : ℂ)‖ :=
      hL₁.eventually (Ioi_mem_nhds (norm_pos_iff.mpr hb₁))
    refine hpos.mono fun n hn hg => ?_
    simp [hg] at hn
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (t₁ - t₂)) atTop (𝓝 (‖b₁‖ / ‖b₂‖)) := by
    refine hdiv.congr' (hne_g.mono fun n hgn => ?_)
    have hsub : u n - (x : ℂ) = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I := by
      simp [u]
    have hpos_r : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hnorm_sub : ‖u n - (x : ℂ)‖ = ((n : ℝ) + 1)⁻¹ := by
      rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg hpos_r.le]
    have hne_sub : u n - (x : ℂ) ≠ 0 := by
      rw [← norm_ne_zero_iff, hnorm_sub]
      exact hpos_r.ne'
    rw [norm_div, norm_div, norm_cpow_ofReal_of_ne_zero hne_sub,
      norm_cpow_ofReal_of_ne_zero hne_sub, hnorm_sub]
    have hg_ne : ‖g (u n)‖ ≠ 0 := norm_ne_zero_iff.mpr hgn
    have hp1 : (((n : ℝ) + 1)⁻¹) ^ t₁ ≠ 0 := (Real.rpow_pos_of_pos hpos_r t₁).ne'
    have hp2 : (((n : ℝ) + 1)⁻¹) ^ t₂ ≠ 0 := (Real.rpow_pos_of_pos hpos_r t₂).ne'
    have hsimp : (‖g (u n)‖ / (((n : ℝ) + 1)⁻¹) ^ t₁) /
        (‖g (u n)‖ / (((n : ℝ) + 1)⁻¹) ^ t₂) =
        (((n : ℝ) + 1)⁻¹) ^ t₂ / (((n : ℝ) + 1)⁻¹) ^ t₁ := by
      field_simp
    rw [hsimp, ← Real.rpow_sub hpos_r, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), neg_sub]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hzero : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (t₁ - t₂)) atTop (𝓝 0) := by
      have h1' : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp h1' |>.congr fun n => by
        simp [neg_sub]
    have heq := tendsto_nhds_unique hratio hzero
    have hpos : 0 < ‖b₁‖ / ‖b₂‖ := div_pos (norm_pos_iff.mpr hb₁) (norm_pos_iff.mpr hb₂)
    linarith
  · have hinf : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (t₁ - t₂)) atTop atTop := by
      have h1' : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_rpow_atTop (sub_pos.mpr hgt)).comp h1'
    exact not_tendsto_atTop_of_tendsto_nhds hratio hinf

private lemma f_hasOrder_int (x : ℝ) :
    ∃ m : ℤ, OMA.S_mo_396186.hasOrder f x (m : ℝ) ∧
      ∀ t : ℝ, OMA.S_mo_396186.hasOrder f x t → t = (m : ℝ) := by
  by_cases hx : ∃ n : ℕ, x = (n : ℝ)
  · rcases hx with ⟨n, rfl⟩
    have hord2 : OMA.S_mo_396186.hasOrder f (n : ℝ) ((-2 : ℤ) : ℝ) := by
      refine ⟨1, one_ne_zero, ?_⟩
      let N : ℕ := max (n + 1) ⌈‖(n : ℂ)‖ + 2⌉₊
      have hN : ‖(n : ℂ)‖ + 2 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
      have hnN : n ∈ Finset.range N := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _))
      let rest : ℂ → ℂ := fun z => (∑ k ∈ (Finset.range N).erase n, term k z) + tail N z
      have hrest_cont : ContinuousAt rest (n : ℂ) := by
        refine (tendsto_finsetSum _ fun k hk => ?_).add (continuousAt_tail hN)
        have hkne : (n : ℂ) - (k : ℂ) ≠ 0 := by
          intro h
          have hk' := Finset.ne_of_mem_erase hk
          exact hk' (Nat.cast_injective (sub_eq_zero.mp h).symm)
        exact (((continuousAt_id.sub continuousAt_const).pow 2).inv₀ (pow_ne_zero 2 hkne)).tendsto
      have hlim : Tendsto (fun z : ℂ => 1 + (z - (n : ℂ)) ^ 2 * rest z)
          (𝓝[OMA.S_mo_396186.upper] (n : ℂ)) (𝓝 1) := by
        have h0 : Tendsto (fun z : ℂ => (z - (n : ℂ)) ^ 2 * rest z)
            (𝓝[OMA.S_mo_396186.upper] (n : ℂ)) (𝓝 0) := by
          have hs : Tendsto (fun z : ℂ => (z - (n : ℂ)) ^ 2) (𝓝 (n : ℂ)) (𝓝 0) := by
            have h1 : Tendsto (fun z : ℂ => z - (n : ℂ)) (𝓝 (n : ℂ)) (𝓝 0) := by
              have := ((continuousAt_id (x := (n : ℂ))).fun_sub (continuousAt_const (y := (n : ℂ)))).tendsto
              simpa using this
            simpa using h1.pow 2
          simpa using (hs.mono_left nhdsWithin_le_nhds).mul (hrest_cont.tendsto.mono_left nhdsWithin_le_nhds)
        simpa using tendsto_const_nhds.add h0
      refine hlim.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
      have hne : z - (n : ℂ) ≠ 0 := by
        intro h
        have him := congrArg Complex.im h
        simp at him
        exact hz.ne' him
      have hcpow : (z - (n : ℂ)) ^ ((((-2 : ℤ) : ℝ) : ℂ)) = ((z - (n : ℂ)) ^ 2)⁻¹ := by
        have h1 : ((((-2 : ℤ) : ℝ) : ℂ)) = ((-2 : ℤ) : ℂ) := by norm_num
        rw [h1, Complex.cpow_intCast, zpow_neg, zpow_ofNat]
      have hsplit : f z = term n z + rest z := by
        rw [f_eq_sum_add_tail N z, ← Finset.add_sum_erase _ _ hnN, add_assoc]
      dsimp only
      rw [Complex.ofReal_natCast, hcpow, hsplit, term, div_inv_eq_mul, add_mul,
        inv_mul_cancel₀ (pow_ne_zero 2 hne), mul_comm (rest z)]
    exact ⟨-2, hord2, fun t ht => hasOrder_unique ht hord2⟩
  · push Not at hx
    have hxC : ∀ n : ℕ, (x : ℂ) ≠ (n : ℂ) := fun n h => hx n (by exact_mod_cast h)
    have hord0 : OMA.S_mo_396186.hasOrder f x ((0 : ℤ) : ℝ) := by
      refine ⟨f (x : ℂ), f_real_ne_zero hx, ?_⟩
      have hcont : Tendsto f (𝓝[OMA.S_mo_396186.upper] (x : ℂ)) (𝓝 (f (x : ℂ))) :=
        (continuousAt_f_of_ne_nat hxC).tendsto.mono_left nhdsWithin_le_nhds
      simpa using hcont
    exact ⟨0, hord0, fun t ht => hasOrder_unique ht hord0⟩

private noncomputable def boundZ (j : ℤ) : ℝ :=
  if j = 0 ∨ j = 1 then 1
  else if 2 ≤ j then (((j - 1 : ℤ) : ℝ) ^ 2)⁻¹
  else (((-j : ℤ) : ℝ) ^ 2)⁻¹

private lemma boundZ_nonneg (j : ℤ) : 0 ≤ boundZ j := by
  unfold boundZ
  split_ifs <;> positivity

private lemma summable_boundZ : Summable boundZ := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · rw [← summable_nat_add_iff 2]
    refine summable_inv_sq_succ.congr fun n => ?_
    unfold boundZ
    have h1 : ¬ ((n + 2 : ℕ) : ℤ) = 0 ∧ ¬ ((n + 2 : ℕ) : ℤ) = 1 := by omega
    have h2 : (2 : ℤ) ≤ ((n + 2 : ℕ) : ℤ) := by omega
    rw [if_neg (not_or.mpr h1), if_pos h2]
    push_cast
    ring_nf
  · rw [← summable_nat_add_iff 1]
    refine summable_inv_sq_succ.congr fun n => ?_
    unfold boundZ
    have h1 : ¬ -(((n + 1 : ℕ) : ℤ)) = 0 ∧ ¬ -(((n + 1 : ℕ) : ℤ)) = 1 := by omega
    have h2 : ¬ (2 : ℤ) ≤ -(((n + 1 : ℕ) : ℤ)) := by omega
    rw [if_neg (not_or.mpr h1), if_neg h2]
    push_cast
    ring_nf

private lemma norm_f_le_of_im_ge_one {z : ℂ} (hz : 1 ≤ z.im) :
    ‖f z‖ ≤ ∑' j : ℤ, boundZ j := by
  let m : ℤ := ⌊z.re⌋
  have hm_le : (m : ℝ) ≤ z.re := Int.floor_le z.re
  have hm_lt : z.re < (m : ℝ) + 1 := Int.lt_floor_add_one z.re
  have hterm_le : ∀ n : ℕ, ‖term n z‖ ≤ boundZ ((n : ℤ) - m) := by
    intro n
    have hsq : (z.re - (n : ℝ)) ^ 2 + 1 ≤ ‖z - (n : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im, sub_zero]
      nlinarith
    have hnorm_term : ‖term n z‖ = (‖z - (n : ℂ)‖ ^ 2)⁻¹ := by
      simp [term, norm_inv, norm_pow]
    rw [hnorm_term]
    set j : ℤ := (n : ℤ) - m
    unfold boundZ
    by_cases h01 : j = 0 ∨ j = 1
    · rw [if_pos h01]
      have h1 : (1 : ℝ) ≤ ‖z - (n : ℂ)‖ ^ 2 := by nlinarith
      exact inv_le_one_of_one_le₀ h1
    · rw [if_neg h01]
      by_cases h2 : 2 ≤ j
      · rw [if_pos h2]
        have hjpos : (0 : ℝ) < ((j - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < j - 1)
        have hdiff : ((j - 1 : ℤ) : ℝ) ≤ (n : ℝ) - z.re := by
          have : ((j - 1 : ℤ) : ℝ) = (n : ℝ) - ((m : ℝ) + 1) := by
            simp only [j]; push_cast; ring
          linarith
        have hsq2 : ((j - 1 : ℤ) : ℝ) ^ 2 ≤ ‖z - (n : ℂ)‖ ^ 2 := by nlinarith
        exact inv_anti₀ (by positivity) hsq2
      · rw [if_neg h2]
        have hjneg : j ≤ -1 := by omega
        have hjpos : (0 : ℝ) < ((-j : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < -j)
        have hdiff : ((-j : ℤ) : ℝ) ≤ z.re - (n : ℝ) := by
          have : ((-j : ℤ) : ℝ) = (m : ℝ) - (n : ℝ) := by
            simp only [j]; push_cast; ring
          linarith
        have hsq2 : ((-j : ℤ) : ℝ) ^ 2 ≤ ‖z - (n : ℂ)‖ ^ 2 := by nlinarith
        exact inv_anti₀ (by positivity) hsq2
  have hinj : Function.Injective (fun n : ℕ => (n : ℤ) - m) := by
    intro a b hab
    have : (a : ℤ) = (b : ℤ) := sub_left_injective hab
    exact_mod_cast this
  have hsum_comp : Summable (fun n : ℕ => boundZ ((n : ℤ) - m)) :=
    summable_boundZ.comp_injective hinj
  have hsum_norm : Summable (fun n : ℕ => ‖term n z‖) := (summable_term z).norm
  calc ‖f z‖ ≤ ∑' n : ℕ, ‖term n z‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, boundZ ((n : ℤ) - m) := hsum_norm.tsum_le_tsum hterm_le hsum_comp
    _ ≤ ∑' j : ℤ, boundZ j := tsum_comp_le_tsum_of_inj summable_boundZ boundZ_nonneg hinj

private lemma f_growth :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun z : ℂ => f z / z ^ (C : ℂ))
      (Filter.comap (fun z : ℂ => ‖z‖) atTop ⊓
        Filter.principal {z : ℂ | 1 ≤ z.im}) (𝓝 0) := by
  refine ⟨1, zero_lt_one, ?_⟩
  let S : ℝ := ∑' j : ℤ, boundZ j
  have hS_nonneg : 0 ≤ S := tsum_nonneg boundZ_nonneg
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' ?_ ?_ (show Tendsto (fun z : ℂ => S / ‖z‖)
      (Filter.comap (fun z : ℂ => ‖z‖) atTop ⊓ Filter.principal {z : ℂ | 1 ≤ z.im}) (𝓝 0) by
    have h1 : Tendsto (fun z : ℂ => ‖z‖)
        (Filter.comap (fun z : ℂ => ‖z‖) atTop ⊓ Filter.principal {z : ℂ | 1 ≤ z.im}) atTop :=
      tendsto_comap.mono_left inf_le_left
    have h2 : Tendsto (fun r : ℝ => S / r) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := S)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    exact h2.comp h1)
  · exact Eventually.of_forall fun z => norm_nonneg _
  · have hmem : ∀ᶠ z : ℂ in Filter.comap (fun z : ℂ => ‖z‖) atTop ⊓
        Filter.principal {z : ℂ | 1 ≤ z.im}, 1 ≤ z.im :=
      Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ hz => hz)
    refine hmem.mono fun z hz => ?_
    have hcp : z ^ ((1 : ℝ) : ℂ) = z := by simp
    rw [hcp, norm_div]
    exact div_le_div_of_nonneg_right (norm_f_le_of_im_ge_one hz) (norm_nonneg z)

private lemma f_poleData_nat (n : ℕ) : OMA.S_mo_396186.poleData f (n : ℝ) 1 0 := by
  refine ⟨fun j => if j = 0 then 1 else 0, by simp, by simp, ?_⟩
  let N : ℕ := max (n + 1) ⌈‖(n : ℂ)‖ + 2⌉₊
  have hN : ‖(n : ℂ)‖ + 2 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
  have hnN : n ∈ Finset.range N := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _))
  let rest : ℂ → ℂ := fun z => (∑ k ∈ (Finset.range N).erase n, term k z) + tail N z
  have hrest_cont : ContinuousAt rest (n : ℂ) := by
    refine (tendsto_finsetSum _ fun k hk => ?_).add (continuousAt_tail hN)
    have hkne : (n : ℂ) - (k : ℂ) ≠ 0 := by
      intro h
      have hk' := Finset.ne_of_mem_erase hk
      exact hk' (Nat.cast_injective (sub_eq_zero.mp h).symm)
    exact (((continuousAt_id.sub continuousAt_const).pow 2).inv₀ (pow_ne_zero 2 hkne)).tendsto
  have h0 : Tendsto (fun z : ℂ => (z - (n : ℂ)) * rest z)
      (𝓝[OMA.S_mo_396186.upper] (n : ℂ)) (𝓝 0) := by
    have hs : Tendsto (fun z : ℂ => z - (n : ℂ)) (𝓝 (n : ℂ)) (𝓝 0) := by
      have := ((continuousAt_id (x := (n : ℂ))).fun_sub (continuousAt_const (y := (n : ℂ)))).tendsto
      simpa using this
    simpa using (hs.mono_left nhdsWithin_le_nhds).mul (hrest_cont.tendsto.mono_left nhdsWithin_le_nhds)
  refine h0.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
  have hne : z - (n : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    exact hz.ne' him
  have hsplit : f z = term n z + rest z := by
    rw [f_eq_sum_add_tail N z, ← Finset.add_sum_erase _ _ hnN, add_assoc]
  dsimp only
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Complex.ofReal_natCast, ↓reduceIte, Nat.sub_zero, pow_one, Nat.one_ne_zero, Nat.sub_self,
    pow_zero, zero_div, add_zero, hsplit, term]
  field_simp
  ring

private lemma not_poleData_neg_one : ¬ OMA.S_mo_396186.poleData f ((-1 : ℤ) : ℝ) 1 0 := by
  rintro ⟨b, hb0, -, hlim⟩
  have hne_nat : ∀ n : ℕ, (-1 : ℂ) ≠ (n : ℂ) := by
    intro n h
    have hre := congrArg Complex.re h
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hf_cont : ContinuousAt f (-1 : ℂ) := continuousAt_f_of_ne_nat hne_nat
  have hsub0 : Tendsto (fun z : ℂ => z - (-1 : ℂ))
      (𝓝[OMA.S_mo_396186.upper] (-1 : ℂ)) (𝓝 0) := by
    have hs : Tendsto (fun z : ℂ => z - (-1 : ℂ)) (𝓝 (-1 : ℂ)) (𝓝 0) := by
      have := ((continuousAt_id (x := (-1 : ℂ))).fun_sub (continuousAt_const (y := (-1 : ℂ)))).tendsto
      simpa using this
    exact hs.mono_left nhdsWithin_le_nhds
  have hmul0 : Tendsto (fun z : ℂ =>
      (z - (-1 : ℂ)) * ((z - (-1 : ℂ)) * f z -
        ∑ j ∈ Finset.range (1 + 1), b j / (z - (-1 : ℂ)) ^ (1 - j)))
      (𝓝[OMA.S_mo_396186.upper] (-1 : ℂ)) (𝓝 0) := by
    have hlim' : Tendsto (fun z : ℂ => (z - (-1 : ℂ)) * f z -
        ∑ j ∈ Finset.range (1 + 1), b j / (z - (-1 : ℂ)) ^ (1 - j))
        (𝓝[OMA.S_mo_396186.upper] (-1 : ℂ)) (𝓝 0) := by
      simpa using hlim
    simpa using hsub0.mul hlim'
  have hlim_neg_b0 : Tendsto (fun z : ℂ =>
      (z - (-1 : ℂ)) ^ 2 * f z - b 0 - (z - (-1 : ℂ)) * b 1)
      (𝓝[OMA.S_mo_396186.upper] (-1 : ℂ)) (𝓝 (-b 0)) := by
    have h1 := ((hsub0.pow 2).mul (hf_cont.tendsto.mono_left nhdsWithin_le_nhds)).sub
      (tendsto_const_nhds (x := b 0))
    have h2 := h1.sub (hsub0.mul (tendsto_const_nhds (x := b 1)))
    simpa using h2
  have hlim_eq : Tendsto (fun z : ℂ =>
      (z - (-1 : ℂ)) ^ 2 * f z - b 0 - (z - (-1 : ℂ)) * b 1)
      (𝓝[OMA.S_mo_396186.upper] (-1 : ℂ)) (𝓝 0) := by
    refine hmul0.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
    have hne : z - (-1 : ℂ) ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      exact hz.ne' him
    dsimp only
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, pow_one, Nat.sub_self, pow_zero, div_one]
    field_simp
    ring
  have : (𝓝[OMA.S_mo_396186.upper] (-1 : ℂ)).NeBot := by
    simpa using neBot_nhdsWithin_upper (-1 : ℝ)
  have hzero : -b 0 = 0 := tendsto_nhds_unique hlim_neg_b0 hlim_eq
  exact hb0 (neg_eq_zero.mp hzero)

end MO396186

theorem OMA.solution : type_of% @OMA.S_mo_396186.main := by
  intro h
  exact MO396186.not_poleData_neg_one
    (h MO396186.f MO396186.f_differentiableOn_upper MO396186.f_hasOrder_int
      MO396186.f_growth 1 0 MO396186.f_poleData_nat (-1) (by norm_num))
