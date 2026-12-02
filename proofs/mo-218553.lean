import OMAStatements.S_mo_218553

namespace OMA.S_mo_218553_proof

open scoped ENNReal Topology
open Filter Metric Set

private abbrev L1 := lp (fun _ : ℕ => ℝ) 1
private abbrev L2 := lp (fun _ : ℕ => ℝ) 2

private lemma one_lt_two_ennreal : (1 : ℝ≥0∞) < 2 :=
  (ENNReal.toReal_lt_toReal ENNReal.one_lt_top.ne ENNReal.ofNat_ne_top).mp (by
    simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num)

local instance instFactOneLeOne : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
local instance instFactOneLeTwo : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_lt_two_ennreal.le⟩

private noncomputable def e1 (i : ℕ) (a : ℝ) : L1 :=
  lp.single (E := fun _ : ℕ => ℝ) 1 i a

private noncomputable def e2 (i : ℕ) (a : ℝ) : L2 :=
  lp.single (E := fun _ : ℕ => ℝ) 2 i a

private lemma L1_summable_norm (x : L1) : Summable (fun k : ℕ => ‖x k‖) := by
  have h := (lp.memℓp x).summable (by simp only [ENNReal.toReal_one]; norm_num)
  simpa only [ENNReal.toReal_one, Real.rpow_one] using h

private lemma L1_norm_eq_tsum (x : L1) : ‖x‖ = ∑' k : ℕ, ‖x k‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp only [ENNReal.toReal_one]; norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]

private noncomputable def toL2 (q : ℕ →₀ ℚ) : L2 :=
  ⟨fun k => (q k : ℝ), by
    refine (memℓp_zero ?_).of_exponent_ge zero_le
    refine q.support.finite_toSet.subset ?_
    intro k (hk : (q k : ℝ) ≠ 0)
    have hq : q k ≠ 0 := fun h => hk (by rw [h, Rat.cast_zero])
    exact Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hq)⟩

private lemma toL2_apply (q : ℕ →₀ ℚ) (k : ℕ) : (toL2 q) k = (q k : ℝ) := rfl

private noncomputable def enum : ℕ → (ℕ →₀ ℚ) :=
  Classical.choose (exists_surjective_nat (ℕ →₀ ℚ))

private lemma enum_surjective : Function.Surjective enum :=
  Classical.choose_spec (exists_surjective_nat (ℕ →₀ ℚ))

private noncomputable def projBall (z : L2) : L2 :=
  if ‖z‖ ≤ 1 then z else ‖z‖⁻¹ • z

private noncomputable def d (k : ℕ) : L2 :=
  projBall (toL2 (enum k))

private lemma projBall_norm_le_one (z : L2) : ‖projBall z‖ ≤ 1 := by
  unfold projBall
  split_ifs with h
  · exact h
  · have hlt : 1 < ‖z‖ := not_le.mp h
    have hpos : 0 < ‖z‖ := lt_trans zero_lt_one hlt
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

private lemma norm_sub_projBall_le (y z : L2) (hy : ‖y‖ ≤ 1) :
    ‖y - projBall z‖ ≤ 2 * ‖y - z‖ := by
  unfold projBall
  split_ifs with h
  · linarith [norm_nonneg (y - z)]
  · have hlt : 1 < ‖z‖ := not_le.mp h
    have hpos : 0 < ‖z‖ := lt_trans zero_lt_one hlt
    have hinv_le : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlt.le
    have hsub_eq : z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z := by
      rw [sub_smul, one_smul]
    have hdiff : ‖z - ‖z‖⁻¹ • z‖ = ‖z‖ - 1 := by
      rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hinv_le),
        sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
    have hrev : ‖z‖ - 1 ≤ ‖y - z‖ := by
      have h1 : ‖z‖ - ‖y‖ ≤ ‖z - y‖ := norm_sub_norm_le z y
      rw [norm_sub_rev z y] at h1
      linarith
    have htri : ‖y - ‖z‖⁻¹ • z‖ ≤ ‖y - z‖ + ‖z - ‖z‖⁻¹ • z‖ := by
      have heq : y - ‖z‖⁻¹ • z = (y - z) + (z - ‖z‖⁻¹ • z) := by abel
      rw [heq]
      exact norm_add_le _ _
    linarith

private lemma dense_d (y : L2) (hy : ‖y‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ‖y - d k‖ < ε := by
  have hsum : HasSum (fun i : ℕ => e2 i (y i)) y :=
    lp.hasSum_single (E := fun _ : ℕ => ℝ) (p := 2) ENNReal.ofNat_ne_top y
  have htend : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, e2 i (y i)) atTop (𝓝 y) :=
    hsum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / 4) (by linarith)
  have htail : ‖y - ∑ i ∈ Finset.range N, e2 i (y i)‖ < ε / 4 := by
    have h := hN N le_rfl
    rw [dist_comm, dist_eq_norm] at h
    exact h
  let δ : ℝ := ε / (4 * ((N : ℝ) + 1))
  have hδ : 0 < δ := by
    dsimp only [δ]
    positivity
  choose r hr using fun i : ℕ => exists_rat_near (y i) hδ
  let q : ℕ →₀ ℚ :=
    Finsupp.onFinset (Finset.range N) (fun i => if i ∈ Finset.range N then r i else 0) (by
      intro i hi
      by_contra hnot
      exact hi (if_neg hnot))
  have hq_eq : toL2 q = ∑ i ∈ Finset.range N, e2 i (r i : ℝ) := by
    apply lp.ext
    funext k
    rw [toL2_apply, lp.coeFn_sum, Finset.sum_apply]
    simp only [e2, lp.coeFn_single, Finset.sum_pi_single]
    dsimp only [q]
    rw [Finsupp.onFinset_apply]
    split_ifs with hk
    · rfl
    · rw [Rat.cast_zero]
  have happrox : ‖(∑ i ∈ Finset.range N, e2 i (y i)) - toL2 q‖ < ε / 4 := by
    rw [hq_eq, ← Finset.sum_sub_distrib]
    have hsub_single : (∑ i ∈ Finset.range N, (e2 i (y i) - e2 i (r i : ℝ))) =
        ∑ i ∈ Finset.range N, e2 i (y i - (r i : ℝ)) :=
      Finset.sum_congr rfl fun i _ =>
        (lp.single_sub (E := fun _ : ℕ => ℝ) 2 i (y i) (r i : ℝ)).symm
    rw [hsub_single]
    have hle : ‖∑ i ∈ Finset.range N, e2 i (y i - (r i : ℝ))‖ ≤ (N : ℝ) * δ := by
      calc ‖∑ i ∈ Finset.range N, e2 i (y i - (r i : ℝ))‖
          ≤ ∑ i ∈ Finset.range N, ‖e2 i (y i - (r i : ℝ))‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range N, |y i - (r i : ℝ)| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [e2]
            rw [lp.norm_single (zero_lt_one.trans one_lt_two_ennreal), Real.norm_eq_abs]
        _ ≤ ∑ _i ∈ Finset.range N, δ := Finset.sum_le_sum fun i _ => (hr i).le
        _ = (N : ℝ) * δ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hNδ : (N : ℝ) * δ < ε / 4 := by
      have hpos : (0 : ℝ) < 4 * ((N : ℝ) + 1) := by positivity
      have h1 : (N : ℝ) * δ * (4 * ((N : ℝ) + 1)) = (N : ℝ) * ε := by
        dsimp only [δ]
        rw [mul_assoc, div_mul_cancel₀ ε hpos.ne']
      have h2 : (N : ℝ) * ε < (ε / 4) * (4 * ((N : ℝ) + 1)) := by nlinarith
      exact lt_of_mul_lt_mul_right (h1.trans_lt h2) hpos.le
    exact lt_of_le_of_lt hle hNδ
  have hyq : ‖y - toL2 q‖ < ε / 2 := by
    have heq : y - toL2 q =
        (y - ∑ i ∈ Finset.range N, e2 i (y i)) +
          ((∑ i ∈ Finset.range N, e2 i (y i)) - toL2 q) := by abel
    rw [heq]
    calc ‖(y - ∑ i ∈ Finset.range N, e2 i (y i)) +
            ((∑ i ∈ Finset.range N, e2 i (y i)) - toL2 q)‖
        ≤ ‖y - ∑ i ∈ Finset.range N, e2 i (y i)‖ +
            ‖(∑ i ∈ Finset.range N, e2 i (y i)) - toL2 q‖ := norm_add_le _ _
      _ < ε / 4 + ε / 4 := add_lt_add htail happrox
      _ = ε / 2 := by ring
  obtain ⟨k, hk⟩ := enum_surjective q
  refine ⟨k, ?_⟩
  calc ‖y - d k‖ = ‖y - projBall (toL2 q)‖ := by rw [d, hk]
    _ ≤ 2 * ‖y - toL2 q‖ := norm_sub_projBall_le y (toL2 q) hy
    _ < 2 * (ε / 2) := by linarith
    _ = ε := by ring

private lemma summable_term (x : L1) : Summable (fun k : ℕ => (x k) • d k) := by
  refine Summable.of_norm_bounded (L1_summable_norm x) (fun k => ?_)
  rw [norm_smul]
  calc ‖x k‖ * ‖d k‖ ≤ ‖x k‖ * 1 :=
        mul_le_mul_of_nonneg_left (projBall_norm_le_one _) (norm_nonneg _)
    _ = ‖x k‖ := mul_one _

private lemma norm_tsum_term_le (x : L1) : ‖∑' k : ℕ, (x k) • d k‖ ≤ ‖x‖ := by
  have hsum : HasSum (fun k : ℕ => ‖x k‖) ‖x‖ := by
    rw [L1_norm_eq_tsum x]
    exact (L1_summable_norm x).hasSum
  refine tsum_of_norm_bounded hsum (fun k => ?_)
  rw [norm_smul]
  calc ‖x k‖ * ‖d k‖ ≤ ‖x k‖ * 1 :=
        mul_le_mul_of_nonneg_left (projBall_norm_le_one _) (norm_nonneg _)
    _ = ‖x k‖ := mul_one _

private noncomputable def Q_lin : L1 →ₗ[ℝ] L2 where
  toFun x := ∑' k : ℕ, (x k) • d k
  map_add' x y := by
    have hadd : (fun k : ℕ => ((x + y) k) • d k) = (fun k : ℕ => (x k) • d k + (y k) • d k) := by
      funext k
      rw [lp.coeFn_add, Pi.add_apply, add_smul]
    rw [hadd]
    exact (summable_term x).tsum_add (summable_term y)
  map_smul' c x := by
    simp only [RingHom.id_apply]
    have hsmul : (fun k : ℕ => ((c • x) k) • d k) = (fun k : ℕ => c • ((x k) • d k)) := by
      funext k
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
    rw [hsmul]
    exact Summable.tsum_const_smul c (summable_term x)

private noncomputable def Q : L1 →L[ℝ] L2 :=
  Q_lin.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact norm_tsum_term_le x)

private lemma Q_apply (x : L1) : Q x = ∑' k : ℕ, (x k) • d k := rfl

private lemma Q_single (k : ℕ) (c : ℝ) : Q (e1 k c) = c • d k := by
  rw [Q_apply]
  rw [tsum_eq_single k (fun j hj => by
    dsimp only [e1]
    have h0 : (lp.single (E := fun _ : ℕ => ℝ) 1 k c) j = 0 := by
      rw [lp.coeFn_single]
      exact Pi.single_eq_of_ne (M := fun _ : ℕ => ℝ) hj c
    rw [h0, zero_smul])]
  dsimp only [e1]
  rw [lp.single_apply_self]

private noncomputable def approxIdx (v : L2) : ℕ :=
  if h : ‖v‖ ≤ 1 then Classical.choose (dense_d v h (by norm_num : (0 : ℝ) < 1 / 2)) else 0

private lemma approxIdx_spec {v : L2} (hv : ‖v‖ ≤ 1) :
    ‖v - d (approxIdx v)‖ < 1 / 2 := by
  unfold approxIdx
  rw [dif_pos hv]
  exact Classical.choose_spec (dense_d v hv (by norm_num : (0 : ℝ) < 1 / 2))

private noncomputable def step (v : L2) : L2 :=
  (2 : ℝ) • (v - d (approxIdx v))

private lemma step_norm_le_one {y : L2} (hy : ‖y‖ ≤ 1) (k : ℕ) : ‖step^[k] y‖ ≤ 1 := by
  induction k with
  | zero =>
    simpa only [Function.iterate_zero_apply] using hy
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [step]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlt : ‖step^[k] y - d (approxIdx (step^[k] y))‖ < 1 / 2 := approxIdx_spec ih
    linarith

private lemma sum_step_eq (y : L2) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k) • d (approxIdx (step^[k] y)) =
      y - ((1 / 2 : ℝ) ^ N) • (step^[N] y) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Function.iterate_zero_apply,
      one_smul, sub_self]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Function.iterate_succ_apply']
    have hstep : ((1 / 2 : ℝ) ^ (N + 1)) • step (step^[N] y) =
        ((1 / 2 : ℝ) ^ N) • (step^[N] y - d (approxIdx (step^[N] y))) := by
      dsimp only [step]
      rw [smul_smul, pow_succ]
      congr 1
      ring
    rw [hstep, smul_sub]
    abel

private lemma Q_surj_unit_ball (y : L2) (hy : ‖y‖ ≤ 1) : ∃ x : L1, Q x = y := by
  let u : ℕ → L1 := fun k => e1 (approxIdx (step^[k] y)) ((1 / 2 : ℝ) ^ k)
  have hu_norm : ∀ k : ℕ, ‖u k‖ = (1 / 2 : ℝ) ^ k := fun k => by
    dsimp only [u, e1]
    rw [lp.norm_single zero_lt_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsum_norm : Summable (fun k : ℕ => ‖u k‖) := by
    rw [show (fun k : ℕ => ‖u k‖) = (fun k : ℕ => (1 / 2 : ℝ) ^ k) from funext hu_norm]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum_u : Summable u := Summable.of_norm hsum_norm
  let x : L1 := ∑' k : ℕ, u k
  refine ⟨x, ?_⟩
  have hpart : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, u k) atTop (𝓝 x) :=
    hsum_u.hasSum.tendsto_sum_nat
  have hL1 : Tendsto (fun N : ℕ => Q (∑ k ∈ Finset.range N, u k)) atTop (𝓝 (Q x)) :=
    (Q.continuous.tendsto x).comp hpart
  have hQ_part : (fun N : ℕ => Q (∑ k ∈ Finset.range N, u k)) =
      (fun N : ℕ => y - ((1 / 2 : ℝ) ^ N) • (step^[N] y)) := by
    funext N
    rw [map_sum]
    have hterm : ∀ k ∈ Finset.range N,
        Q (u k) = ((1 / 2 : ℝ) ^ k) • d (approxIdx (step^[k] y)) := fun k _ =>
      Q_single (approxIdx (step^[k] y)) ((1 / 2 : ℝ) ^ k)
    rw [Finset.sum_congr rfl hterm]
    exact sum_step_eq y N
  rw [hQ_part] at hL1
  have htail : Tendsto (fun N : ℕ => ((1 / 2 : ℝ) ^ N) • (step^[N] y)) atTop (𝓝 (0 : L2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (1 / 2 : ℝ) ^ N * ‖step^[N] y‖
        ≤ (1 / 2 : ℝ) ^ N * 1 :=
          mul_le_mul_of_nonneg_left (step_norm_le_one hy N) (by positivity)
      _ = (1 / 2 : ℝ) ^ N := mul_one _
  have hL2 : Tendsto (fun N : ℕ => y - ((1 / 2 : ℝ) ^ N) • (step^[N] y)) atTop (𝓝 (y - 0)) :=
    tendsto_const_nhds.sub htail
  have hEq : Q x = y - 0 := tendsto_nhds_unique hL1 hL2
  rwa [sub_zero] at hEq

private lemma Q_surjective : Function.Surjective Q := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by rw [hy, map_zero]⟩
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let y' : L2 := ‖y‖⁻¹ • y
    have hy' : ‖y'‖ ≤ 1 := by
      dsimp only [y']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    obtain ⟨x', hx'⟩ := Q_surj_unit_ball y' hy'
    refine ⟨‖y‖ • x', ?_⟩
    rw [map_smul, hx']
    dsimp only [y']
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

private noncomputable def M : Submodule ℝ L1 :=
  LinearMap.ker Q.toLinearMap

private lemma M_isClosed : IsClosed (M : Set L1) := by
  have hEq : (M : Set L1) = Q ⁻¹' ({0} : Set L2) := by
    ext x
    simp only [SetLike.mem_coe, M, LinearMap.mem_ker, Set.mem_preimage, Set.mem_singleton_iff]
    rfl
  rw [hEq]
  exact isClosed_singleton.preimage Q.continuous

private noncomputable def Qbar : (L1 ⧸ M) →L[ℝ] L2 :=
  M.liftQL Q le_rfl

private lemma Qbar_ker : Qbar.ker = ⊥ := by
  change LinearMap.ker (M.liftQ Q.toLinearMap le_rfl) = ⊥
  exact Submodule.ker_liftQ_eq_bot' M Q.toLinearMap rfl

private lemma Qbar_range : Qbar.range = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro y
  obtain ⟨x, hx⟩ := Q_surjective y
  refine ⟨Submodule.Quotient.mk x, ?_⟩
  change Q x = y
  exact hx

private noncomputable def quotEquiv : (L1 ⧸ M) ≃L[ℝ] L2 :=
  letI : NormedAddCommGroup (L1 ⧸ M) :=
    Submodule.Quotient.normedAddCommGroup (hS := M_isClosed) M
  ContinuousLinearEquiv.ofBijective Qbar Qbar_ker Qbar_range

private lemma Qbar_quotEquiv_symm (y : L2) : Qbar (quotEquiv.symm y) = y := by
  change quotEquiv (quotEquiv.symm y) = y
  exact quotEquiv.apply_symm_apply y

private theorem disproof_aux : ¬ (type_of% @OMA.S_mo_218553.main) := by
  intro hmain
  let T : L2 →L[ℝ] (L1 ⧸ M) := quotEquiv.symm.toContinuousLinearMap
  have hT : IsCompactOperator T :=
    hmain 1 2 one_lt_two_ennreal ENNReal.ofNat_lt_top M M_isClosed T
  have hid_comp : IsCompactOperator ((⇑Qbar) ∘ (⇑T)) := hT.clm_comp Qbar
  have hcomp_id : ((⇑Qbar) ∘ (⇑T)) = (id : L2 → L2) := by
    funext y
    exact Qbar_quotEquiv_symm y
  have hid : IsCompactOperator (id : L2 → L2) := hcomp_id ▸ hid_comp
  rcases hid with ⟨K, hK, hK0⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hK0
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let u : ℕ → L2 := fun n => e2 n r
  have huK : ∀ n : ℕ, u n ∈ K := fun n => by
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [u, e2]
    rw [lp.norm_single (zero_lt_one.trans one_lt_two_ennreal), Real.norm_eq_abs, abs_of_pos hr]
    exact half_lt_self hε
  have hu_dist : ∀ i j : ℕ, i ≠ j → r ≤ dist (u i) (u j) := by
    intro i j hij
    rw [dist_eq_norm]
    have h1 : ‖(u i - u j) i‖ ≤ ‖u i - u j‖ :=
      lp.norm_apply_le_norm (zero_lt_one.trans one_lt_two_ennreal).ne' (u i - u j) i
    have h2 : (u i - u j) i = r := by
      rw [lp.coeFn_sub, Pi.sub_apply]
      dsimp only [u, e2]
      have h0 : (lp.single (E := fun _ : ℕ => ℝ) 2 j r) i = 0 := by
        rw [lp.coeFn_single]
        exact Pi.single_eq_of_ne (M := fun _ : ℕ => ℝ) hij r
      rw [lp.single_apply_self, h0, sub_zero]
    rw [h2, Real.norm_eq_abs, abs_of_pos hr] at h1
    exact h1
  obtain ⟨a, _, φ, hφ_mono, hφ_tendsto⟩ := hK.tendsto_subseq huK
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_tendsto (r / 2) (half_pos hr)
  have h1 : dist (u (φ N)) a < r / 2 := hN N le_rfl
  have h2 : dist (u (φ (N + 1))) a < r / 2 := hN (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := (hφ_mono (Nat.lt_succ_self N)).ne
  have hge : r ≤ dist (u (φ N)) (u (φ (N + 1))) := hu_dist (φ N) (φ (N + 1)) hne
  have htri : dist (u (φ N)) (u (φ (N + 1))) ≤ dist (u (φ N)) a + dist a (u (φ (N + 1))) :=
    dist_triangle (u (φ N)) a (u (φ (N + 1)))
  rw [dist_comm a (u (φ (N + 1)))] at htri
  linarith

end OMA.S_mo_218553_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218553.main) :=
  OMA.S_mo_218553_proof.disproof_aux
