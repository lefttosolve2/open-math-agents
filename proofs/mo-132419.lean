import OMAStatements.S_mo_132419
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Lagrange

open Filter Topology Set OMA.S_mo_132419
open scoped Manifold Polynomial

/-!
# Disproof of MathOverflow 132419

We construct a proper holomorphic mapping `b : ℂ → ℂ⁴` (modeled on `(Fin 1 → ℂ) → (Fin 4 → ℂ)`,
both connected finite-dimensional Stein manifolds) with unbounded finite fibers. Setting
`a_{k, j} = (3 / 2) · 4^{k + 1} + j / (k + 1)` for `k : ℕ` and `j : Fin (k + 1)`, we define:
1. the entire canonical product `P(z) = ∏_{k ≥ 0} ∏_{j < k + 1} (1 - z / a_{k, j})`, whose zero set
   is precisely `{a_{k, j}}`;
2. an entire function `G(z)` built as a locally uniformly convergent Lagrange polynomial telescope
   satisfying `G(a_{k, j}) = k + 2` for every `k` and `j`;
3. two entire lacunary power series `S_F(z)` and `S_H(z)` such that `‖P(z) S_F(z)‖ ≥ k + 1` on the
   compact even-shell complement `{4^{k+1} ≤ ‖z‖ ≤ 2 · 4^{k+1}, ‖G_{k+1}(z)‖ ≤ k + 3/2}` and
   `‖P(z) S_H(z)‖ ≥ k + 1` on the odd annulus `{2 · 4^{k+1} ≤ ‖z‖ ≤ 4^{k+2}}`.

Then `b(z) = (P(z), G(z), P(z) S_F(z), P(z) S_H(z))` is entire and coercive (`‖b(z)‖ → ∞` as
`‖z‖ → ∞`), hence proper, while for every `M : ℕ` the fiber `b ⁻¹' {(0, M + 2, 0, 0)}` equals
`{a_{M, j} : j : Fin (M + 1)}` and has exact cardinality `M + 1`.
-/

namespace OMA.P_mo_132419

/-! ### Step 1: `Fin n → ℂ` is a connected Stein manifold of complex dimension `n` -/

private lemma isSteinManifold_euclidean (n : ℕ) : IsSteinManifold n (Fin n → ℂ) := by
  have hcoord : ∀ i : Fin n, IsHolomorphicFn n (fun z : Fin n → ℂ => z i) := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).differentiable.mdifferentiable
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    let R' : ℝ := max R 0
    have hsub : holoHull n K ⊆ Metric.closedBall 0 R' := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
      intro i
      refine hx (fun z => z i) (hcoord i) R' fun y hy => ?_
      have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hy
      exact (norm_le_pi_norm y i).trans (hyR.trans (le_max_left R 0))
    have hclosed : IsClosed (holoHull n K) := by
      have heq : holoHull n K =
          ⋂ (f : (Fin n → ℂ) → ℂ) (_ : IsHolomorphicFn n f)
            (C : ℝ) (_ : ∀ y ∈ K, ‖f y‖ ≤ C), {x | ‖f x‖ ≤ C} := by
        ext x; simp [holoHull]
      rw [heq]
      exact isClosed_iInter fun f => isClosed_iInter fun hf =>
        isClosed_iInter fun C => isClosed_iInter fun _ =>
          isClosed_le hf.continuous.norm continuous_const
    exact (isCompact_closedBall (0 : Fin n → ℂ) R').of_isClosed_subset hclosed hsub
  · intro x y hxy
    have ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
    exact ⟨fun z => z i, hcoord i, hi⟩
  · intro x
    refine ⟨fun i y => y i, hcoord, ?_⟩
    have hid : mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (fun y : Fin n → ℂ => y) x =
        ContinuousLinearMap.id ℂ (Fin n → ℂ) := mfderiv_id
    rw [hid]
    exact Function.bijective_id

/-! ### Step 2: Nodes `a_{k, j}` and entire canonical product `P : ℂ → ℂ` -/

/-- Radius scale `rad k = 4^(k + 1)`. -/
private def rad (k : ℕ) : ℝ := (4 : ℝ) ^ (k + 1)

private lemma rad_pos (k : ℕ) : 0 < rad k := by unfold rad; positivity

private lemma rad_ge_four (k : ℕ) : 4 ≤ rad k := by
  unfold rad
  calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
    _ ≤ (4 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos k)

/-- Distinct real nodes `node k j ∈ [(3/2) * 4^(k+1), (7/4) * 4^(k+1))` for `j : Fin (k + 1)`. -/
private noncomputable def nodeR (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  (3 / 2 : ℝ) * rad k + ((j : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)

private noncomputable def node (k : ℕ) (j : Fin (k + 1)) : ℂ := (nodeR k j : ℂ)

private lemma nodeR_bounds (k : ℕ) (j : Fin (k + 1)) :
    (3 / 2 : ℝ) * rad k ≤ nodeR k j ∧ nodeR k j < (7 / 4 : ℝ) * rad k := by
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hk.le
  have hj1 : ((j : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) < 1 :=
    (div_lt_one hk).mpr (Nat.cast_lt.mpr j.2)
  have hr : 4 ≤ rad k := rad_ge_four k
  exact ⟨by unfold nodeR; linarith, by unfold nodeR; linarith⟩

private lemma nodeR_pos (k : ℕ) (j : Fin (k + 1)) : 0 < nodeR k j := by
  have := (nodeR_bounds k j).1
  linarith [rad_pos k]

private lemma norm_node (k : ℕ) (j : Fin (k + 1)) : ‖node k j‖ = nodeR k j := by
  rw [node, Complex.norm_real, Real.norm_of_nonneg (nodeR_pos k j).le]

private lemma node_inj {k₁ k₂ : ℕ} {j₁ : Fin (k₁ + 1)} {j₂ : Fin (k₂ + 1)}
    (h : node k₁ j₁ = node k₂ j₂) : k₁ = k₂ ∧ j₁.1 = j₂.1 := by
  have hr : nodeR k₁ j₁ = nodeR k₂ j₂ := Complex.ofReal_injective h
  have h1 := nodeR_bounds k₁ j₁
  have h2 := nodeR_bounds k₂ j₂
  have hk : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : 4 * rad k₁ ≤ rad k₂ := by
        unfold rad
        calc 4 * (4 : ℝ) ^ (k₁ + 1) = (4 : ℝ) ^ (k₁ + 2) := by ring
          _ ≤ (4 : ℝ) ^ (k₂ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [rad_pos k₁]
    · have hle : 4 * rad k₂ ≤ rad k₁ := by
        unfold rad
        calc 4 * (4 : ℝ) ^ (k₂ + 1) = (4 : ℝ) ^ (k₂ + 2) := by ring
          _ ≤ (4 : ℝ) ^ (k₁ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [rad_pos k₂]
  subst hk
  refine ⟨rfl, ?_⟩
  unfold nodeR at hr
  have hkpos : ((k₁ + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hdiv : ((j₁ : ℕ) : ℝ) / ((k₁ + 1 : ℕ) : ℝ) = ((j₂ : ℕ) : ℝ) / ((k₁ + 1 : ℕ) : ℝ) := by
    linarith
  have hcast : ((j₁ : ℕ) : ℝ) = ((j₂ : ℕ) : ℝ) := (div_left_inj' hkpos).mp hdiv
  exact Nat.cast_injective hcast

/-- Factor polynomial for block `k` and partial product `partP N z`. -/
private noncomputable def blockFactor (k : ℕ) (z : ℂ) : ℂ :=
  ∏ j : Fin (k + 1), (1 - z / node k j)

private noncomputable def partP (N : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.range N, blockFactor k z

private lemma summable_block_bound (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * R / rad k) := by
  -- Since `k + 1 ≤ 2^(k + 1)`, `(k + 1) / 4^(k + 1) ≤ (1 / 2)^(k + 1)`.
  have hgeom : Summable (fun k : ℕ => R * ((1 / 2 : ℝ) ^ (k + 1))) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      Nat.succ_injective).mul_left R
  refine Summable.of_nonneg_of_le
    (fun k => div_nonneg (mul_nonneg (Nat.cast_nonneg _) hR) (rad_pos k).le)
    (fun k => ?_) hgeom
  have hk2 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
  unfold rad
  rw [div_le_iff₀ (by positivity)]
  calc ((k + 1 : ℕ) : ℝ) * R ≤ (2 : ℝ) ^ (k + 1) * R := mul_le_mul_of_nonneg_right hk2 hR
    _ = R * (1 / 2 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (k + 1) := by
        rw [mul_assoc, ← mul_pow]; norm_num; ring

private lemma finite_prod_sub_one_le {ι : Type*} (s : Finset ι) (u : ι → ℂ) :
    ‖(∏ i ∈ s, (1 + u i)) - 1‖ ≤ (∏ i ∈ s, (1 + ‖u i‖)) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hsplit : (1 + u a) * (∏ i ∈ s, (1 + u i)) - 1 =
        u a * ((∏ i ∈ s, (1 + u i)) - 1) + u a + ((∏ i ∈ s, (1 + u i)) - 1) := by ring
    rw [hsplit]
    have h1 : ‖u a * ((∏ i ∈ s, (1 + u i)) - 1) + u a + ((∏ i ∈ s, (1 + u i)) - 1)‖ ≤
        ‖u a‖ * ‖(∏ i ∈ s, (1 + u i)) - 1‖ + ‖u a‖ + ‖(∏ i ∈ s, (1 + u i)) - 1‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact le_of_eq (norm_mul _ _)
    refine h1.trans ?_
    nlinarith [norm_nonneg (u a)]

private lemma norm_blockFactor_sub_one_le (k : ℕ) {z : ℂ} {R : ℝ} (hR : 0 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖blockFactor k z - 1‖ ≤ Real.exp (((k + 1 : ℕ) : ℝ) * R / rad k) - 1 := by
  have heq : blockFactor k z = ∏ j : Fin (k + 1), (1 + (-z / node k j)) := by
    unfold blockFactor; refine Finset.prod_congr rfl fun j _ => by ring
  rw [heq]
  have hterm : ∀ j : Fin (k + 1), ‖-z / node k j‖ ≤ R / rad k := fun j => by
    rw [norm_div, norm_neg, norm_node]
    have hnr : rad k ≤ nodeR k j := by linarith [(nodeR_bounds k j).1, rad_pos k]
    exact div_le_div₀ hR hz (rad_pos k) hnr
  refine (finite_prod_sub_one_le Finset.univ _).trans ?_
  have hprod : ∏ j : Fin (k + 1), (1 + ‖-z / node k j‖) ≤
      Real.exp (((k + 1 : ℕ) : ℝ) * R / rad k) := by
    calc ∏ j : Fin (k + 1), (1 + ‖-z / node k j‖)
        ≤ ∏ _j : Fin (k + 1), Real.exp (R / rad k) :=
          Finset.prod_le_prod (fun _ _ => by positivity) fun j _ =>
            (add_le_add_right (hterm j) 1).trans (by linarith [Real.add_one_le_exp (R / rad k)])
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * (R / rad k)) := by
          rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul]
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * R / rad k) := by rw [mul_div_assoc]
  linarith

private lemma exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ 2 * t := by
  have h1 : 0 < 1 - t := by linarith
  have hle : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 : Real.exp t ≤ 1 + 2 * t := by
    have hneg : Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hneg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    calc (1 : ℝ) ≤ (1 - t) * (1 + 2 * t) := by nlinarith
      _ ≤ Real.exp (-t) * (1 + 2 * t) := mul_le_mul_of_nonneg_right hle (by linarith)
      _ = (1 + 2 * t) * Real.exp (-t) := mul_comm _ _
  linarith

private lemma partP_uniformCauchyOn_closedBall (R : ℝ) (hR : 0 ≤ R) :
    UniformCauchySeqOn partP atTop (Metric.closedBall (0 : ℂ) R) := by
  let b (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) * R / rad k
  have hb_nn : ∀ k, 0 ≤ b k := fun k =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hR) (rad_pos k).le
  have hb_sum : Summable b := summable_block_bound R hR
  let a (k : ℕ) : ℝ := Real.exp (b k) - 1
  have ha_nn : ∀ k, 0 ≤ a k := fun k => sub_nonneg.mpr (Real.one_le_exp (hb_nn k))
  have ha_sum : Summable a := by
    refine Summable.of_norm_bounded_eventually_nat (hb_sum.mul_left 2) ?_
    filter_upwards [hb_sum.tendsto_atTop_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
    rw [Real.norm_of_nonneg (ha_nn k)]
    exact exp_sub_one_le_two_mul (hb_nn k) hk.le
  have hM : ∀ N z, z ∈ Metric.closedBall (0 : ℂ) R →
      ‖partP N z‖ ≤ Real.exp (∑' k, b k) := fun N z hz => by
    have hz' : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hz
    calc ‖partP N z‖ = ∏ k ∈ Finset.range N, ‖blockFactor k z‖ := by
          unfold partP; exact norm_prod _ _
      _ ≤ ∏ k ∈ Finset.range N, Real.exp (b k) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => ?_
          have h1 := norm_blockFactor_sub_one_le k hR hz'
          have h2 : ‖blockFactor k z‖ ≤ 1 + ‖blockFactor k z - 1‖ := by
            simpa using norm_add_le (1 : ℂ) (blockFactor k z - 1)
          linarith
      _ = Real.exp (∑ k ∈ Finset.range N, b k) := by rw [Real.exp_sum]
      _ ≤ Real.exp (∑' k, b k) :=
          Real.exp_le_exp.mpr (hb_sum.sum_le_tsum (Finset.range N) fun k _ => hb_nn k)
  let M : ℝ := Real.exp (∑' k, b k)
  have hstep : ∀ {m n : ℕ}, m ≤ n → ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖partP n z - partP m z‖ ≤ M * ∑ k ∈ Finset.Ico m n, a k := by
    intro m n hmn z hz
    have hz' : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hz
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have hpn : partP (n + 1) z - partP m z =
          partP n z * (blockFactor n z - 1) + (partP n z - partP m z) := by
        simp only [partP, Finset.prod_range_succ]; ring
      rw [hpn, Finset.sum_Ico_succ_top hmn, mul_add, add_comm (M * _)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ih)
      rw [norm_mul]
      exact mul_le_mul (hM n z hz) (norm_blockFactor_sub_one_le n hR hz')
        (norm_nonneg _) (Real.exp_nonneg _)
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hMpos : 0 < M := Real.exp_pos _
  have htail : Tendsto (fun N => ∑ k ∈ Finset.range N, a k) atTop (𝓝 (∑' k, a k)) :=
    ha_sum.hasSum.tendsto_sum_nat
  obtain ⟨N₀, hN₀⟩ := (Metric.cauchySeq_iff.mp htail.cauchySeq) (ε / M) (div_pos hε hMpos)
  refine ⟨N₀, fun m hm n hn z hz => ?_⟩
  rw [dist_eq_norm]
  wlog hle : m ≤ n generalizing m n
  · rw [norm_sub_rev]; exact this n hn m hm (le_of_not_ge hle)
  have hsum_eq : (∑ k ∈ Finset.range n, a k) - (∑ k ∈ Finset.range m, a k) =
      ∑ k ∈ Finset.Ico m n, a k := by
    linarith [Finset.sum_range_add_sum_Ico a hle]
  have hd := hN₀ n hn m hm
  rw [Real.dist_eq, hsum_eq, abs_of_nonneg (Finset.sum_nonneg fun k _ => ha_nn k)] at hd
  calc ‖partP m z - partP n z‖ = ‖partP n z - partP m z‖ := norm_sub_rev _ _
    _ ≤ M * ∑ k ∈ Finset.Ico m n, a k := hstep hle z hz
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hd hMpos
    _ = ε := mul_div_cancel₀ ε hMpos.ne'

private noncomputable def canonP (z : ℂ) : ℂ := limUnder atTop (fun N => partP N z)

private lemma tendstoUniformlyOn_partP (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn partP canonP atTop (Metric.closedBall (0 : ℂ) R) := by
  have hc := partP_uniformCauchyOn_closedBall R hR
  refine hc.tendstoUniformlyOn_of_tendsto fun z hz => ?_
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq hz)
  simpa only [canonP, hw.limUnder_eq] using hw

private lemma canonP_differentiable : Differentiable ℂ canonP := by
  have hloc : TendstoLocallyUniformlyOn partP canonP atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    exact (tendstoUniformlyOn_partP (max R 0) (le_max_right R 0)).mono
      (hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0)))
  have hdiff : ∀ N, DifferentiableOn ℂ (partP N) univ := fun N => by
    unfold partP blockFactor
    exact (Differentiable.fun_finsetProd fun k _ =>
      Differentiable.fun_finsetProd fun j _ =>
        (differentiable_const 1).sub (differentiable_id.div_const (node k j))).differentiableOn
  exact differentiableOn_univ.mp (hloc.differentiableOn (Eventually.of_forall hdiff) isOpen_univ)

private lemma canonP_eq_zero_iff (z : ℂ) :
    canonP z = 0 ↔ ∃ (k : ℕ) (j : Fin (k + 1)), z = node k j := by
  have htend : Tendsto (fun N => partP N z) atTop (𝓝 (canonP z)) :=
    (tendstoUniformlyOn_partP ‖z‖ (norm_nonneg z)).tendsto_at
      (by simp [Metric.mem_closedBall])
  constructor
  · intro hz0
    by_contra hnot_ex
    have hnot : ∀ (k : ℕ) (j : Fin (k + 1)), z ≠ node k j := fun k j h => hnot_ex ⟨k, j, h⟩
    let b (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) * ‖z‖ / rad k
    have hb_nn : ∀ k, 0 ≤ b k := fun k =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg z)) (rad_pos k).le
    have hb_sum : Summable b := summable_block_bound ‖z‖ (norm_nonneg z)
    have hbt : Tendsto (fun k => Real.exp (b k) - 1) atTop (𝓝 0) := by
      simpa using (Real.continuous_exp.tendsto 0).comp hb_sum.tendsto_atTop_zero |>.sub_const 1
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hbt.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    have hpref_ne : partP N₀ z ≠ 0 := by
      unfold partP blockFactor
      refine Finset.prod_ne_zero_iff.mpr fun k _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      intro h0
      have hne : node k j ≠ 0 := Complex.ofReal_ne_zero.mpr (nodeR_pos k j).ne'
      exact hnot k j ((div_eq_one_iff_eq hne).mp (sub_eq_zero.mp h0).symm)
    have hexp_low : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → Real.exp (-2 * t) ≤ 1 - t := fun t _ ht1 => by
      have h1 : 0 < 1 - t := by linarith
      rw [show -2 * t = -(2 * t) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have he : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
      calc (1 : ℝ) ≤ (1 - t) * (1 + 2 * t) := by nlinarith
        _ ≤ (1 - t) * Real.exp (2 * t) := mul_le_mul_of_nonneg_left he h1.le
    have ha_sum : Summable (fun k => Real.exp (b k) - 1) := by
      refine Summable.of_norm_bounded_eventually_nat (hb_sum.mul_left 2) ?_
      filter_upwards [hb_sum.tendsto_atTop_zero.eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (hb_nn k)))]
      exact exp_sub_one_le_two_mul (hb_nn k) hk.le
    let δ : ℝ := ‖partP N₀ z‖ * Real.exp (-2 * ∑' k, (Real.exp (b k) - 1))
    have hδ : 0 < δ := mul_pos (norm_pos_iff.mpr hpref_ne) (Real.exp_pos _)
    have hlow : ∀ N ≥ N₀, δ ≤ ‖partP N z‖ := fun N hN => by
      have hsplit : partP N z = partP N₀ z * ∏ k ∈ Finset.Ico N₀ N, blockFactor k z := by
        unfold partP; exact (Finset.prod_range_mul_prod_Ico _ hN).symm
      rw [hsplit, norm_mul, norm_prod]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc Real.exp (-2 * ∑' k, (Real.exp (b k) - 1))
          ≤ Real.exp (-2 * ∑ k ∈ Finset.Ico N₀ N, (Real.exp (b k) - 1)) := by
            refine Real.exp_le_exp.mpr ?_
            have hle := ha_sum.sum_le_tsum (Finset.Ico N₀ N) fun k _ =>
              sub_nonneg.mpr (Real.one_le_exp (div_nonneg
                (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg z)) (rad_pos k).le))
            linarith
        _ = ∏ k ∈ Finset.Ico N₀ N, Real.exp (-2 * (Real.exp (b k) - 1)) := by
            rw [Finset.mul_sum, Real.exp_sum]
        _ ≤ ∏ k ∈ Finset.Ico N₀ N, ‖blockFactor k z‖ := by
            refine Finset.prod_le_prod (fun _ _ => Real.exp_nonneg _) fun k hk => ?_
            have hk0 : N₀ ≤ k := (Finset.mem_Ico.mp hk).1
            have ht0 : 0 ≤ Real.exp (b k) - 1 :=
              sub_nonneg.mpr (Real.one_le_exp (div_nonneg
                (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg z)) (rad_pos k).le))
            have ht1 : Real.exp (b k) - 1 ≤ 1 / 2 := (hN₀ k hk0).le
            have hbf := norm_blockFactor_sub_one_le k (norm_nonneg z) le_rfl
            have htri : 1 - ‖blockFactor k z - 1‖ ≤ ‖blockFactor k z‖ := by
              have := norm_add_le (blockFactor k z) (1 - blockFactor k z)
              rw [norm_sub_rev] at this; simpa using this
            exact (hexp_low _ ht0 ht1).trans (by linarith)
    have hlim : δ ≤ ‖canonP z‖ :=
      ge_of_tendsto htend.norm (eventually_atTop.mpr ⟨N₀, hlow⟩)
    rw [hz0, norm_zero] at hlim
    linarith
  · rintro ⟨k, j, rfl⟩
    have hzero : ∀ N ≥ k + 1, partP N (node k j) = 0 := fun N hN => by
      unfold partP
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hN) ?_
      unfold blockFactor
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have hne : node k j ≠ 0 := Complex.ofReal_ne_zero.mpr (nodeR_pos k j).ne'
      rw [div_self hne, sub_self]
    exact tendsto_nhds_unique htend
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k + 1, fun N hN => (hzero N hN).symm⟩))

/-! ### Step 3: Entire Lagrange telescope `funG : ℂ → ℂ` with `funG (node k j) = k + 2` -/

private lemma exists_pow_step {r₁ r₂ : ℝ} (B : ℝ) {ε : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂)
    (hε : 0 < ε) : ∃ d : ℕ, B * (r₁ / r₂) ^ d ≤ ε := by
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hr
  have hq : r₁ / r₂ < 1 := (div_lt_one hr₂).mpr hr
  have ht : Tendsto (fun d : ℕ => B * (r₁ / r₂) ^ d) atTop (𝓝 (B * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr₁ hr₂.le) hq).const_mul B
  rw [mul_zero] at ht
  exact (ht.eventually (ge_mem_nhds hε)).exists

private lemma poly_diff (p : ℂ[X]) : Differentiable ℂ (fun z => p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun z => (p + q).eval z) = fun z => p.eval z + q.eval z :=
      funext fun _ => Polynomial.eval_add
    rw [heq]; exact Differentiable.add hp hq
  | monomial n a =>
    have heq : (fun z => (Polynomial.monomial n a).eval z) = fun z => a * z ^ n :=
      funext fun _ => Polynomial.eval_monomial
    rw [heq]; exact (differentiable_fun_id.pow n).const_mul a

private noncomputable def prevNodesPoly (k : ℕ) : ℂ[X] :=
  ∏ m ∈ Finset.range k, ∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (node m j))

private lemma prevNodesPoly_eval_zero {m k : ℕ} (hmk : m < k) (j : Fin (m + 1)) :
    (prevNodesPoly k).eval (node m j) = 0 := by
  unfold prevNodesPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hmk) ?_
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private lemma prevNodesPoly_eval_ne_zero (k : ℕ) (j : Fin (k + 1)) :
    (prevNodesPoly k).eval (node k j) ≠ 0 := by
  unfold prevNodesPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun m hm => ?_
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine sub_ne_zero.mpr fun heq => ?_
  have hmk : m < k := Finset.mem_range.mp hm
  have := (node_inj heq.symm).1
  omega

/-- Single interpolation step: given a polynomial `g`, produces a polynomial `g'` agreeing with `g`
at all `node m i` (`m < k`), taking value `k + 2` at all `node k j`, and within `(1/2)^(k+2)` of
`g` on `closedBall 0 (2 * rad (k - 1))` (using radius `rad k / 2` for `k ≥ 0`). -/
private lemma exists_interp_step (k : ℕ) (g : ℂ[X]) :
    ∃ g' : ℂ[X],
      (∀ m < k, ∀ i : Fin (m + 1), g'.eval (node m i) = g.eval (node m i)) ∧
      (∀ j : Fin (k + 1), g'.eval (node k j) = ((k + 2 : ℕ) : ℂ)) ∧
      (∀ z : ℂ, ‖z‖ ≤ (1 / 2 : ℝ) * rad k → ‖g'.eval z - g.eval z‖ ≤ (1 / 2 : ℝ) ^ (k + 2)) := by
  let r₀ : ℝ := rad k
  have hr₀ : 0 < r₀ := rad_pos k
  let s : Finset (Fin (k + 1)) := Finset.univ
  have hinj : Set.InjOn (node k) (s : Set (Fin (k + 1))) := fun j₁ _ j₂ _ h =>
    Fin.ext (node_inj h).2
  -- Bound the Lagrange basis polynomials and `prevNodesPoly k` on `‖z‖ ≤ (1/2) * rad k`.
  have hbasis_bd : ∀ j : Fin (k + 1), ∃ Bj : ℝ, 0 ≤ Bj ∧
      ∀ z : ℂ, ‖z‖ ≤ (1 / 2 : ℝ) * r₀ →
        ‖(prevNodesPoly k * Lagrange.basis s (node k) j).eval z‖ ≤ Bj := fun j => by
    let p := prevNodesPoly k * Lagrange.basis s (node k) j
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) ((1 / 2 : ℝ) * r₀)).exists_bound_of_continuousOn
      (poly_diff p).continuous.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun z hz =>
      (hB z (by simpa [Metric.mem_closedBall] using hz)).trans (le_max_left _ _)⟩
  choose Bj hBj_nn hBj using hbasis_bd
  let target (j : Fin (k + 1)) : ℂ :=
    (((k + 2 : ℕ) : ℂ) - g.eval (node k j)) / (prevNodesPoly k).eval (node k j)
  let Btot : ℝ := ∑ j : Fin (k + 1), Bj j * ‖target j‖
  obtain ⟨d, hd⟩ := exists_pow_step Btot (half_pos hr₀).le (half_lt_self hr₀)
    (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2))
  let val (j : Fin (k + 1)) : ℂ := target j * ((r₀ : ℂ) / node k j) ^ d
  let L : ℂ[X] := Lagrange.interpolate s (node k) val
  let step : ℂ[X] := prevNodesPoly k * (Polynomial.C ((r₀ : ℂ)⁻¹) * Polynomial.X) ^ d * L
  refine ⟨g + step, ?_, ?_, ?_⟩
  · intro m hm i
    simp [step, prevNodesPoly_eval_zero hm i]
  · intro j
    have hL : L.eval (node k j) = val j :=
      Lagrange.eval_interpolate_at_node val hinj (Finset.mem_univ j)
    have hQ : (prevNodesPoly k).eval (node k j) ≠ 0 := prevNodesPoly_eval_ne_zero k j
    have hn : node k j ≠ 0 := Complex.ofReal_ne_zero.mpr (nodeR_pos k j).ne'
    have hr₀c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
    simp only [Polynomial.eval_add, step, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, hL, val, target]
    have hpow : ((r₀ : ℂ)⁻¹ * node k j) ^ d * ((r₀ : ℂ) / node k j) ^ d = 1 := by
      rw [← mul_pow, inv_mul_eq_div, div_mul_div_cancel₀ hr₀c, div_self hn, one_pow]
    calc g.eval (node k j) + (prevNodesPoly k).eval (node k j) *
            ((r₀ : ℂ)⁻¹ * node k j) ^ d *
            ((((k + 2 : ℕ) : ℂ) - g.eval (node k j)) / (prevNodesPoly k).eval (node k j) *
              ((r₀ : ℂ) / node k j) ^ d)
        = g.eval (node k j) + (prevNodesPoly k).eval (node k j) *
            ((((k + 2 : ℕ) : ℂ) - g.eval (node k j)) / (prevNodesPoly k).eval (node k j)) *
            (((r₀ : ℂ)⁻¹ * node k j) ^ d * ((r₀ : ℂ) / node k j) ^ d) := by ring
      _ = ((k + 2 : ℕ) : ℂ) := by rw [hpow, mul_one, mul_div_cancel₀ _ hQ]; ring
  · intro z hz
    have hdiff : (g + step).eval z - g.eval z = step.eval z := by simp
    rw [hdiff]
    have hstep_eq : step.eval z = ((r₀ : ℂ)⁻¹ * z) ^ d *
        ∑ j : Fin (k + 1), val j * (prevNodesPoly k * Lagrange.basis s (node k) j).eval z := by
      simp only [step, L, Lagrange.interpolate_apply, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hstep_eq, norm_mul]
    have hpow1 : ‖((r₀ : ℂ)⁻¹ * z) ^ d‖ ≤ ((1 / 2 : ℝ) * r₀ / r₀) ^ d := by
      rw [norm_pow, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr₀.le,
        inv_mul_eq_div]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz hr₀.le) d
    have hval_le : ∀ j, ‖val j‖ ≤ ‖target j‖ := fun j => by
      simp only [val, norm_mul, norm_pow, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hr₀.le, norm_node]
      have hle1 : r₀ / nodeR k j ≤ 1 :=
        (div_le_one (nodeR_pos k j)).mpr (by linarith [(nodeR_bounds k j).1])
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (div_nonneg hr₀.le (nodeR_pos k j).le) hle1)
    have hsum_le : ‖∑ j : Fin (k + 1),
        val j * (prevNodesPoly k * Lagrange.basis s (node k) j).eval z‖ ≤ Btot := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul (hBj j z hz) (hval_le j) (norm_nonneg _) (hBj_nn j)
    calc ‖((r₀ : ℂ)⁻¹ * z) ^ d‖ * ‖∑ j : Fin (k + 1), _‖
        ≤ ((1 / 2 : ℝ) * r₀ / r₀) ^ d * Btot :=
          mul_le_mul hpow1 hsum_le (norm_nonneg _) (by positivity)
      _ = Btot * (r₀ / 2 / r₀) ^ d := by ring
      _ ≤ (1 / 2 : ℝ) ^ (k + 2) := hd

private noncomputable def polyG : ℕ → ℂ[X]
  | 0 => 0
  | k + 1 => (exists_interp_step k (polyG k)).choose

private lemma polyG_spec (k : ℕ) :
    (∀ m < k, ∀ i : Fin (m + 1), (polyG (k + 1)).eval (node m i) = (polyG k).eval (node m i)) ∧
    (∀ j : Fin (k + 1), (polyG (k + 1)).eval (node k j) = ((k + 2 : ℕ) : ℂ)) ∧
    (∀ z : ℂ, ‖z‖ ≤ (1 / 2 : ℝ) * rad k →
      ‖(polyG (k + 1)).eval z - (polyG k).eval z‖ ≤ (1 / 2 : ℝ) ^ (k + 2)) :=
  (exists_interp_step k (polyG k)).choose_spec

private lemma polyG_node {k N : ℕ} (hN : k + 1 ≤ N) (j : Fin (k + 1)) :
    (polyG N).eval (node k j) = ((k + 2 : ℕ) : ℂ) := by
  induction N, hN using Nat.le_induction with
  | base => exact (polyG_spec k).2.1 j
  | succ N hN ih => rw [(polyG_spec N).1 k (by omega) j, ih]

private noncomputable def funG (z : ℂ) : ℂ :=
  (polyG 0).eval z + ∑' k : ℕ, ((polyG (k + 1)).eval z - (polyG k).eval z)

private lemma summable_polyG_diff_on_ball (K : ℕ) :
    ∀ z : ℂ, ‖z‖ ≤ (1 / 2 : ℝ) * rad K →
      ∀ k ≥ K, ‖(polyG (k + 1)).eval z - (polyG k).eval z‖ ≤ (1 / 2 : ℝ) ^ (k + 2) := by
  intro z hz k hk
  have hrad : rad K ≤ rad k := by
    unfold rad; exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hk 1)
  exact (polyG_spec k).2.2 z (hz.trans (by linarith))

private lemma tendstoUniformlyOn_polyG (K : ℕ) :
    TendstoUniformlyOn (fun N z => (polyG N).eval z) funG atTop
      (Metric.closedBall (0 : ℂ) ((1 / 2 : ℝ) * rad K)) := by
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 2)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun a b h => by omega)
  have hsum_z : ∀ z ∈ Metric.closedBall (0 : ℂ) ((1 / 2 : ℝ) * rad K),
      Summable (fun k : ℕ => (polyG (k + 1)).eval z - (polyG k).eval z) := fun z hz => by
    have hz' : ‖z‖ ≤ (1 / 2 : ℝ) * rad K := by simpa [Metric.mem_closedBall] using hz
    exact Summable.of_norm_bounded_eventually_nat hgeom
      (eventually_atTop.mpr ⟨K, summable_polyG_diff_on_ball K z hz'⟩)
  have htel : ∀ N z, (polyG N).eval z =
      (polyG 0).eval z + ∑ k ∈ Finset.range N, ((polyG (k + 1)).eval z - (polyG k).eval z) := by
    intro N z; induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; ring
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htail : Tendsto (fun N => ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 2)) atTop (𝓝 0) := by
    have : ∀ N, (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 2)) =
        (1 / 2 : ℝ) ^ N * ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) := fun N => by
      rw [← tsum_mul_left]; refine tsum_congr fun k => by ring
    simp_rw [this]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htail.eventually (gt_mem_nhds hε))
  refine eventually_atTop.mpr ⟨max K N₁, fun N hN z hz => ?_⟩
  have hNK : K ≤ N := (le_max_left _ _).trans hN
  have hNN₁ : N₁ ≤ N := (le_max_right _ _).trans hN
  have hz' : ‖z‖ ≤ (1 / 2 : ℝ) * rad K := by simpa [Metric.mem_closedBall] using hz
  have hs := hsum_z z hz
  have hrem : funG z - (polyG N).eval z =
      ∑' k : ℕ, ((polyG (k + N + 1)).eval z - (polyG (k + N)).eval z) := by
    unfold funG
    rw [htel N z, ← hs.sum_add_tsum_nat_add N]; ring
  rw [dist_eq_norm, hrem]
  have hs_shift : Summable (fun k : ℕ => ‖(polyG (k + N + 1)).eval z - (polyG (k + N)).eval z‖) :=
    (hs.comp_injective (add_left_injective N)).norm
  have hg_shift : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + N + 2)) :=
    hgeom.comp_injective (add_left_injective N)
  calc ‖∑' k : ℕ, ((polyG (k + N + 1)).eval z - (polyG (k + N)).eval z)‖
      ≤ ∑' k : ℕ, ‖(polyG (k + N + 1)).eval z - (polyG (k + N)).eval z‖ :=
        norm_tsum_le_tsum_norm hs_shift
    _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 2) :=
        hs_shift.tsum_le_tsum
          (fun k => summable_polyG_diff_on_ball K z hz' (k + N) (by omega)) hg_shift
    _ < ε := hN₁ N hNN₁

private lemma funG_differentiable : Differentiable ℂ funG := by
  have hloc : TendstoLocallyUniformlyOn (fun N z => (polyG N).eval z) funG atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro S _ hS
    obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨K, hK⟩ : ∃ K : ℕ, R ≤ (1 / 2 : ℝ) * rad K := by
      obtain ⟨K, hK⟩ := exists_nat_gt (max R 0)
      refine ⟨K, (le_max_left R 0).trans (hK.le.trans ?_)⟩
      have h4 : ∀ n : ℕ, ((n : ℝ) + 1) * 2 ≤ (4 : ℝ) ^ (n + 1) := fun n => by
        induction n with
        | zero => norm_num
        | succ m ih =>
          push_cast; rw [pow_succ]
          have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
          linarith
      unfold rad; linarith [h4 K]
    exact (tendstoUniformlyOn_polyG K).mono
      (hR.trans (Metric.closedBall_subset_closedBall hK))
  exact differentiableOn_univ.mp (hloc.differentiableOn
    (Eventually.of_forall fun N => (poly_diff (polyG N)).differentiableOn) isOpen_univ)

private lemma funG_node (k : ℕ) (j : Fin (k + 1)) : funG (node k j) = ((k + 2 : ℕ) : ℂ) := by
  have hmem : node k j ∈ Metric.closedBall (0 : ℂ) ((1 / 2 : ℝ) * rad (k + 1)) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_node]
    have h1 := (nodeR_bounds k j).2
    have h2 : rad (k + 1) = 4 * rad k := by unfold rad; ring
    linarith [rad_pos k]
  have ht := (tendstoUniformlyOn_polyG (k + 1)).tendsto_at hmem
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (eventually_atTop.mpr ⟨k + 1, fun N hN => (polyG_node hN j).symm⟩))

private lemma funG_close_on_even (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 2 * rad k) :
    ‖funG z - (polyG (k + 1)).eval z‖ ≤ 1 / 2 := by
  have hz' : ‖z‖ ≤ (1 / 2 : ℝ) * rad (k + 1) := by
    have : rad (k + 1) = 4 * rad k := by unfold rad; ring
    linarith
  have ht := (tendstoUniformlyOn_polyG (k + 1)).tendsto_at
    (show z ∈ Metric.closedBall 0 _ by simpa [Metric.mem_closedBall] using hz')
  have hbd : ∀ N ≥ k + 1, ‖(polyG N).eval z - (polyG (k + 1)).eval z‖ ≤
      (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (N - k) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => norm_num
    | succ N hN ih =>
      have hsplit : (polyG (N + 1)).eval z - (polyG (k + 1)).eval z =
          ((polyG (N + 1)).eval z - (polyG N).eval z) +
            ((polyG N).eval z - (polyG (k + 1)).eval z) := by ring
      rw [hsplit]
      have h1 := summable_polyG_diff_on_ball (k + 1) z hz' N hN
      have h2 : (1 / 2 : ℝ) ^ (N + 2) ≤ (1 / 2 : ℝ) ^ (N + 1 - k) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h3 : (1 / 2 : ℝ) ^ (N - k) = 2 * (1 / 2 : ℝ) ^ (N + 1 - k) := by
        have : N + 1 - k = (N - k) + 1 := by omega
        rw [this, pow_succ]; ring
      exact (norm_add_le _ _).trans (by linarith)
  refine le_of_tendsto (ht.sub_const _).norm (eventually_atTop.mpr ⟨k + 1, fun N hN => ?_⟩)
  exact (hbd N hN).trans (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N - k) by positivity])

/-! ### Step 4: Gap-series builder giving `|canonP z * S z| ≥ k + 1` on disjoint compact shells -/

/-- Given compact sets `C k ⊆ {rIn k ≤ ‖z‖ ≤ rOut k}` disjoint from all nodes, with
`2 * rOut k ≤ rIn (k + 1)` and `4 ≤ rIn 0`, builds an entire function `S : ℂ → ℂ` such that
`‖canonP z * S z‖ ≥ k + 1` for all `k` and all `z ∈ C k`. -/
private lemma exists_entire_dominating (rIn rOut : ℕ → ℝ) (C : ℕ → Set ℂ)
    (hr0 : 4 ≤ rIn 0)
    (hio : ∀ k, rIn k ≤ rOut k)
    (hgap : ∀ k, (3 / 2 : ℝ) * rOut k ≤ rIn (k + 1))
    (hC_cpt : ∀ k, IsCompact (C k))
    (hC_ann : ∀ k, ∀ z ∈ C k, rIn k ≤ ‖z‖ ∧ ‖z‖ ≤ rOut k)
    (hC_nz : ∀ k, ∀ z ∈ C k, canonP z ≠ 0) :
    ∃ S : ℂ → ℂ, Differentiable ℂ S ∧ ∀ k, ∀ z ∈ C k, ((k + 1 : ℕ) : ℝ) ≤ ‖canonP z * S z‖ := by
  have hrIn_pos : ∀ k, 0 < rIn k := fun k => by
    induction k with
    | zero => linarith
    | succ k ih => linarith [hio k, hgap k]
  -- Positive lower bound `δ k > 0` for `‖canonP z‖` on each compact `C k`.
  have hδ_ex : ∀ k, ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ C k, δ ≤ ‖canonP z‖ := fun k => by
    by_cases hne : (C k).Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := (hC_cpt k).exists_isMinOn hne canonP_differentiable.continuous.norm.continuousOn
      exact ⟨‖canonP z₀‖, norm_pos_iff.mpr (hC_nz k z₀ hz₀), fun z hz => hmin hz⟩
    · exact ⟨1, one_pos, fun z hz => False.elim (hne ⟨z, hz⟩)⟩
  choose δ hδ_pos hδ using hδ_ex
  -- Inductively pick `(α k, d k)` with `0 < α k`, `α k * rIn k ^ d k ≥ target_k`, and for `k ≥ 1`,
  -- `α k * rOut (k - 1) ^ d k ≤ (1 / 2) ^ (k + 1)`.
  let rPrev (k : ℕ) : ℝ := match k with | 0 => 2 | k + 1 => rOut k
  have hrPrev_pos : ∀ k, 0 < rPrev k := fun k => by
    cases k with
    | zero => norm_num
    | succ k => linarith [hrIn_pos k, hio k]
  have hrPrev_lt : ∀ k, rPrev k < rIn k := fun k => by
    cases k with
    | zero => simp [rPrev]; linarith
    | succ k => simp [rPrev]; linarith [hrIn_pos k, hio k, hgap k]
  have hstep : ∀ (k : ℕ) (prevSum : ℝ), 0 ≤ prevSum →
      ∃ p : { q : ℝ × ℕ // 0 ≤ q.1 },
        p.1.1 * rPrev k ^ p.1.2 ≤ (1 / 2 : ℝ) ^ (k + 1) ∧
        (((k + 1 : ℕ) : ℝ) / δ k + 1 + prevSum) ≤ p.1.1 * rIn k ^ p.1.2 := fun k prevSum hps => by
    have hdk : 0 < δ k := hδ_pos k
    have hri : 0 < rIn k := hrIn_pos k
    let T : ℝ := ((k + 1 : ℕ) : ℝ) / δ k + 1 + prevSum
    have hT : 0 < T := add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) hdk.le) one_pos) hps
    obtain ⟨d, hd⟩ := exists_pow_step T (hrPrev_pos k).le (hrPrev_lt k)
      (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1))
    refine ⟨⟨(T / rIn k ^ d, d), div_nonneg hT.le (pow_nonneg hri.le d)⟩, ?_, ?_⟩
    · dsimp only; rwa [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
    · dsimp only; rw [div_mul_cancel₀ _ (pow_ne_zero d hri.ne')]
  -- Build the prefix function `buildPrefix n : Fin n → { q : ℝ × ℕ // 0 ≤ q.1 }` by recursion on `n`.
  let buildPrefix : ∀ n : ℕ, Fin n → { q : ℝ × ℕ // 0 ≤ q.1 } :=
    Nat.rec Fin.elim0 fun k prev =>
      let prevSum : ℝ := ∑ m : Fin k, (prev m).1.1 * rOut k ^ (prev m).1.2
      have hnn : 0 ≤ prevSum := Finset.sum_nonneg fun m _ =>
        mul_nonneg (prev m).2 (pow_nonneg ((hrIn_pos k).trans_le (hio k)).le _)
      Fin.snoc prev (hstep k prevSum hnn).choose
  have hprefix : ∀ {k n : ℕ} (hkn : k < n),
      buildPrefix n ⟨k, hkn⟩ = buildPrefix (k + 1) (Fin.last k) := by
    intro k n hkn
    induction n, hkn using Nat.le_induction with
    | base => rfl
    | succ n hkn ih =>
      exact (@Fin.snoc_castSucc n (fun _ => { q : ℝ × ℕ // 0 ≤ q.1 }) _
        (buildPrefix n) ⟨k, hkn⟩).trans ih
  let build (k : ℕ) : ℝ × ℕ := (buildPrefix (k + 1) (Fin.last k)).1
  have hbuild : ∀ k : ℕ,
      0 ≤ (build k).1 ∧
      (build k).1 * rPrev k ^ (build k).2 ≤ (1 / 2 : ℝ) ^ (k + 1) ∧
      (((k + 1 : ℕ) : ℝ) / δ k + 1 +
        ∑ m ∈ Finset.range k, (build m).1 * rOut k ^ (build m).2) ≤
        (build k).1 * rIn k ^ (build k).2 := fun k => by
    let prev := buildPrefix k
    let prevSum : ℝ := ∑ m : Fin k, (prev m).1.1 * rOut k ^ (prev m).1.2
    have hnn : 0 ≤ prevSum := Finset.sum_nonneg fun m _ =>
      mul_nonneg (prev m).2 (pow_nonneg ((hrIn_pos k).trans_le (hio k)).le _)
    have hlast : build k = ((hstep k prevSum hnn).choose).1 := by
      exact congrArg Subtype.val
        (@Fin.snoc_last k (fun _ => { q : ℝ × ℕ // 0 ≤ q.1 })
          (hstep k prevSum hnn).choose prev)
    have hsp := (hstep k prevSum hnn).choose_spec
    have hprev_eq : prevSum = ∑ m ∈ Finset.range k, (build m).1 * rOut k ^ (build m).2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hp : prev m = buildPrefix (m.1 + 1) (Fin.last m.1) := hprefix m.2
      simp only [build, hp]
    refine ⟨hlast ▸ ((hstep k prevSum hnn).choose).2, hlast ▸ hsp.1, ?_⟩
    rw [← hprev_eq, hlast]; exact hsp.2
  have hrOut_mono : ∀ {a b : ℕ}, a ≤ b → rOut a ≤ rOut b := fun {a b} hab => by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact ih.trans (by linarith [hrIn_pos b, hio b, hgap b, hio (b + 1)])
  have hrOut_unbdd : ∀ R : ℝ, ∃ K : ℕ, R ≤ rOut K := fun R => by
    have hgrow : ∀ K : ℕ, 4 * (3 / 2 : ℝ) ^ K ≤ rOut K := fun K => by
      induction K with
      | zero => simp; linarith [hio 0]
      | succ K ih =>
        rw [pow_succ]
        have := hgap K; have := hio (K + 1); nlinarith
    obtain ⟨K, hK⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).eventually
      (eventually_ge_atTop (R / 4)) |>.exists
    exact ⟨K, by nlinarith [hgrow K]⟩
  let term (k : ℕ) (z : ℂ) : ℂ := ((build k).1 : ℂ) * z ^ (build k).2
  have hterm_bd : ∀ K k : ℕ, K < k → ∀ z : ℂ, ‖z‖ ≤ rOut K →
      ‖term k z‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := fun K k hKk z hz => by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hle : ‖z‖ ≤ rPrev (k' + 1) := hz.trans (hrOut_mono (by omega))
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hbuild (k' + 1)).1]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hle _)
      (hbuild _).1).trans (hbuild (k' + 1)).2.1
  let S (z : ℂ) : ℂ := ∑' k : ℕ, term k z
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
  have hsum_S : ∀ K z, ‖z‖ ≤ rOut K → Summable (fun k => term k z) := fun K z hz =>
    Summable.of_norm_bounded_eventually_nat hgeom
      (eventually_atTop.mpr ⟨K + 1, fun k hk => hterm_bd K k hk z hz⟩)
  have hS_diff : Differentiable ℂ S := by
    have hloc : TendstoLocallyUniformlyOn (fun N z => ∑ k ∈ Finset.range N, term k z) S
        atTop univ := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
      intro W _ hW
      obtain ⟨R, hR⟩ := hW.isBounded.subset_closedBall (0 : ℂ)
      obtain ⟨K, hK⟩ := hrOut_unbdd R
      refine (Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_).mono
        (hR.trans (Metric.closedBall_subset_closedBall hK))
      have htail : Tendsto (fun N => (1 / 2 : ℝ) ^ N * ∑' k, (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const _
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htail.eventually (gt_mem_nhds hε))
      refine eventually_atTop.mpr ⟨max (K + 1) N₁, fun N hN z hz => ?_⟩
      have hz' : ‖z‖ ≤ rOut K := by simpa [Metric.mem_closedBall] using hz
      have hs := hsum_S K z hz'
      rw [dist_eq_norm, show S z - ∑ k ∈ Finset.range N, term k z =
          ∑' k, term (k + N) z from by unfold S; rw [← hs.sum_add_tsum_nat_add N]; ring]
      have hs' := (hs.comp_injective (add_left_injective N)).norm
      have hg' := hgeom.comp_injective (add_left_injective N)
      calc ‖∑' k, term (k + N) z‖ ≤ ∑' k, ‖term (k + N) z‖ := norm_tsum_le_tsum_norm hs'
        _ ≤ ∑' k, (1 / 2 : ℝ) ^ (k + N + 1) :=
            hs'.tsum_le_tsum (fun k => hterm_bd K (k + N)
              (by have := le_max_left (K + 1) N₁; omega) z hz') hg'
        _ = (1 / 2 : ℝ) ^ N * ∑' k, (1 / 2 : ℝ) ^ (k + 1) := by
            rw [← tsum_mul_left]; exact tsum_congr fun k => by ring
        _ < ε := hN₁ N ((le_max_right _ _).trans hN)
    exact differentiableOn_univ.mp (hloc.differentiableOn
      (Eventually.of_forall fun N => (Differentiable.fun_sum fun k _ =>
        (differentiable_id.pow _).const_mul _).differentiableOn) isOpen_univ)
  refine ⟨S, hS_diff, fun k z hz => ?_⟩
  obtain ⟨hz1, hz2⟩ := hC_ann k z hz
  have hs := hsum_S k z hz2
  have hsplit : S z = term k z + (∑ m ∈ Finset.range k, term m z) +
      ∑' j : ℕ, term (j + (k + 1)) z := by
    unfold S
    rw [← hs.sum_add_tsum_nat_add (k + 1), Finset.sum_range_succ]; ring
  have hmain_lb : ((k + 1 : ℕ) : ℝ) / δ k + 1 +
      (∑ m ∈ Finset.range k, (build m).1 * rOut k ^ (build m).2) ≤ ‖term k z‖ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hbuild k).1]
    exact (hbuild k).2.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hrIn_pos k).le hz1 _) (hbuild k).1)
  have hprev_ub : ‖∑ m ∈ Finset.range k, term m z‖ ≤
      ∑ m ∈ Finset.range k, (build m).1 * rOut k ^ (build m).2 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hbuild m).1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz2 _) (hbuild m).1
  have htail_ub : ‖∑' j : ℕ, term (j + (k + 1)) z‖ ≤ 1 := by
    have hs' := (hs.comp_injective (add_left_injective (k + 1))).norm
    have hg' : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) := hgeom
    calc ‖∑' j, term (j + (k + 1)) z‖ ≤ ∑' j, ‖term (j + (k + 1)) z‖ :=
          norm_tsum_le_tsum_norm hs'
      _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) :=
          hs'.tsum_le_tsum (fun j => (hterm_bd k (j + (k + 1)) (by omega) z hz2).trans
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))) hg'
      _ = 1 := by
          have : (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) = fun j => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j :=
            funext fun j => by ring
          rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hS_lb : ((k + 1 : ℕ) : ℝ) / δ k ≤ ‖S z‖ := by
    have htri : ‖term k z‖ ≤ ‖S z‖ + ‖∑ m ∈ Finset.range k, term m z‖ +
        ‖∑' j : ℕ, term (j + (k + 1)) z‖ := by
      have heq : term k z = S z - (∑ m ∈ Finset.range k, term m z) -
          ∑' j : ℕ, term (j + (k + 1)) z := by linear_combination -hsplit
      calc ‖term k z‖ = ‖S z - _ - _‖ := congrArg norm heq
        _ ≤ ‖S z - _‖ + ‖∑' j, term (j + (k + 1)) z‖ := norm_sub_le _ _
        _ ≤ ‖S z‖ + ‖∑ m ∈ Finset.range k, term m z‖ + _ :=
            add_le_add (norm_sub_le _ _) le_rfl
    linarith
  rw [norm_mul]
  calc ((k + 1 : ℕ) : ℝ) = δ k * (((k + 1 : ℕ) : ℝ) / δ k) :=
        (mul_div_cancel₀ _ (hδ_pos k).ne').symm
    _ ≤ ‖canonP z‖ * ‖S z‖ :=
        mul_le_mul (hδ k z hz) hS_lb (div_nonneg (Nat.cast_nonneg _) (hδ_pos k).le)
          (norm_nonneg _)

/-! ### Step 5: Assemble the proper holomorphic map `b : (Fin 1 → ℂ) → (Fin 3 → ℂ)` -/

private theorem main_false : ¬ (type_of% @OMA.S_mo_132419.main) := by
  intro hmain
  -- Even shell remnants `CE k = {rad k ≤ ‖z‖ ≤ 2 * rad k ∧ ‖(polyG (k+1)).eval z‖ ≤ k + 3/2}`.
  let CE (k : ℕ) : Set ℂ :=
    {z | rad k ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * rad k ∧ ‖(polyG (k + 1)).eval z‖ ≤ ((k + 1 : ℕ) : ℝ) + 1 / 2}
  have hCE_cpt : ∀ k, IsCompact (CE k) := fun k =>
    (isCompact_closedBall (0 : ℂ) (2 * rad k)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        ((isClosed_le continuous_norm continuous_const).inter
          (isClosed_le (poly_diff (polyG (k + 1))).continuous.norm continuous_const)))
      (fun z hz => by simpa [Metric.mem_closedBall] using hz.2.1)
  have hCE_nz : ∀ k, ∀ z ∈ CE k, canonP z ≠ 0 := fun k z hz h0 => by
    obtain ⟨m, j, rfl⟩ := (canonP_eq_zero_iff z).mp h0
    have hn := norm_node m j
    have hb := nodeR_bounds m j
    have hkm : m = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 4 * rad m ≤ rad k := by
          unfold rad
          calc 4 * (4 : ℝ) ^ (m + 1) = (4 : ℝ) ^ (m + 2) := by ring
            _ ≤ (4 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith [hz.1, rad_pos m]
      · have : 4 * rad k ≤ rad m := by
          unfold rad
          calc 4 * (4 : ℝ) ^ (k + 1) = (4 : ℝ) ^ (k + 2) := by ring
            _ ≤ (4 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith [hz.2.1, rad_pos k]
    subst hkm
    have hev : ‖(polyG (m + 1)).eval (node m j)‖ = ((m + 2 : ℕ) : ℝ) := by
      rw [(polyG_spec m).2.1 j, Complex.norm_natCast]
    have hle := hz.2.2
    rw [hev] at hle
    push_cast at hle; linarith
  obtain ⟨SF, hSF_diff, hSF_lb⟩ := exists_entire_dominating
    rad (fun k => 2 * rad k) CE (by unfold rad; norm_num)
    (fun k => by linarith [rad_pos k])
    (fun k => by
      have hr : rad (k + 1) = 4 * rad k := by unfold rad; ring
      linarith [rad_pos k])
    hCE_cpt (fun k z hz => ⟨hz.1, hz.2.1⟩) hCE_nz
  -- Odd shells `CO k = {2 * rad k ≤ ‖z‖ ≤ 4 * rad k}`, disjoint from all nodes.
  let CO (k : ℕ) : Set ℂ := {z | 2 * rad k ≤ ‖z‖ ∧ ‖z‖ ≤ 4 * rad k}
  have hCO_cpt : ∀ k, IsCompact (CO k) := fun k =>
    (isCompact_closedBall (0 : ℂ) (4 * rad k)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun z hz => by simpa [Metric.mem_closedBall] using hz.2)
  have hCO_nz : ∀ k, ∀ z ∈ CO k, canonP z ≠ 0 := fun k z hz h0 => by
    obtain ⟨m, j, rfl⟩ := (canonP_eq_zero_iff z).mp h0
    have hn := norm_node m j
    have hb := nodeR_bounds m j
    rcases le_or_gt m k with hle | hgt
    · have : rad m ≤ rad k := by
        unfold rad; exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hle 1)
      linarith [hz.1, rad_pos m]
    · have : 4 * rad k ≤ rad m := by
        unfold rad
        calc 4 * (4 : ℝ) ^ (k + 1) = (4 : ℝ) ^ (k + 2) := by ring
          _ ≤ (4 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [hz.2, rad_pos k]
  obtain ⟨SH, hSH_diff, hSH_lb⟩ := exists_entire_dominating
    (fun k => 2 * rad k) (fun k => 4 * rad k) CO (by unfold rad; norm_num)
    (fun k => by linarith [rad_pos k])
    (fun k => by
      have hr : rad (k + 1) = 4 * rad k := by unfold rad; ring
      linarith [rad_pos k])
    hCO_cpt (fun k z hz => hz) hCO_nz
  -- Define `b : (Fin 1 → ℂ) → (Fin 4 → ℂ)`.
  let b : (Fin 1 → ℂ) → (Fin 4 → ℂ) := fun x =>
    ![canonP (x 0), funG (x 0), canonP (x 0) * SF (x 0), canonP (x 0) * SH (x 0)]
  have hb_diff : Differentiable ℂ b := by
    rw [differentiable_pi]
    have hp0 : Differentiable ℂ (fun x : Fin 1 → ℂ => x 0) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).differentiable
    intro i; fin_cases i
    · exact canonP_differentiable.comp hp0
    · exact funG_differentiable.comp hp0
    · exact (canonP_differentiable.mul hSF_diff).comp hp0
    · exact (canonP_differentiable.mul hSH_diff).comp hp0
  -- Coercivity `‖b x‖ → ∞` as `‖x‖ → ∞`, hence `IsProperMap b`.
  have hcoercive : ∀ (k : ℕ) (x : Fin 1 → ℂ), rad k ≤ ‖x 0‖ → ((k + 1 : ℕ) : ℝ) ≤ ‖b x‖ := by
    intro k x hx
    have hex : ∃ m ≥ k, rad m ≤ ‖x 0‖ ∧ ‖x 0‖ ≤ 4 * rad m := by
      obtain ⟨M, hM⟩ : ∃ M : ℕ, ‖x 0‖ < 4 * rad M := by
        obtain ⟨M, hM⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).eventually
          (eventually_gt_atTop ‖x 0‖) |>.exists
        exact ⟨M, hM.trans_le (by
          unfold rad; rw [pow_succ]; linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ M by positivity])⟩
      let P (n : ℕ) : Prop := ‖x 0‖ < 4 * rad n
      classical
      let m := Nat.find (⟨M, hM⟩ : ∃ n, P n)
      have hm_ub : ‖x 0‖ < 4 * rad m := Nat.find_spec (⟨M, hM⟩ : ∃ n, P n)
      have hkm : k ≤ m := by
        by_contra hlt
        have : 4 * rad m ≤ rad k := by
          unfold rad
          calc 4 * (4 : ℝ) ^ (m + 1) = (4 : ℝ) ^ (m + 2) := by ring
            _ ≤ (4 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      refine ⟨m, hkm, ?_, hm_ub.le⟩
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · have hk0 : k = 0 := by omega
        rw [hm0]; rwa [hk0] at hx
      · have hnot : ¬ P (m - 1) := Nat.find_min (⟨M, hM⟩ : ∃ n, P n) (Nat.sub_lt hmpos one_pos)
        have hrad_eq : 4 * rad (m - 1) = rad m := by
          unfold rad
          have : m - 1 + 1 + 1 = m + 1 := by omega
          calc 4 * (4 : ℝ) ^ (m - 1 + 1) = (4 : ℝ) ^ (m - 1 + 1 + 1) := by ring
            _ = (4 : ℝ) ^ (m + 1) := by rw [this]
        linarith [le_of_not_gt hnot]
    obtain ⟨m, hkm, hm1, hm2⟩ := hex
    have hkm' : ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    refine hkm'.trans ?_
    by_cases h2 : ‖x 0‖ ≤ 2 * rad m
    · by_cases hg : ‖(polyG (m + 1)).eval (x 0)‖ ≤ ((m + 1 : ℕ) : ℝ) + 1 / 2
      · exact (hSF_lb m (x 0) ⟨hm1, h2, hg⟩).trans (norm_le_pi_norm (b x) 2)
      · have hcl := funG_close_on_even m h2
        have htri : ‖(polyG (m + 1)).eval (x 0)‖ ≤
            ‖funG (x 0)‖ + ‖funG (x 0) - (polyG (m + 1)).eval (x 0)‖ := by
          simpa [norm_sub_rev] using
            norm_add_le (funG (x 0)) ((polyG (m + 1)).eval (x 0) - funG (x 0))
        have hfg : ((m + 1 : ℕ) : ℝ) ≤ ‖funG (x 0)‖ := by linarith [lt_of_not_ge hg]
        exact hfg.trans (norm_le_pi_norm (b x) 1)
    · exact (hSH_lb m (x 0) ⟨le_of_not_ge h2, hm2⟩).trans (norm_le_pi_norm (b x) 3)
  have hb_proper : IsProperMap b := by
    rw [isProperMap_iff_ultrafilter]
    refine ⟨hb_diff.continuous, fun ℱ y hℱ => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ‖y‖
    have hball_y : Metric.ball y 1 ∈ ℱ.map b :=
      hℱ (Metric.ball_mem_nhds y one_pos)
    have hball_x : Metric.closedBall (0 : Fin 1 → ℂ) (rad k) ∈ (ℱ : Filter (Fin 1 → ℂ)) := by
      refine Filter.mem_of_superset hball_y fun x hx => ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (rad_pos k).le]
      intro i; fin_cases i
      by_contra hgt
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ ‖b x‖ := hcoercive k x (le_of_not_ge hgt)
      have h2 : ‖b x - y‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have h3 : ‖b x‖ ≤ ‖b x - y‖ + ‖y‖ := by simpa using norm_add_le (b x - y) y
      push_cast at h1; linarith
    obtain ⟨x, _, hlim⟩ := (isCompact_closedBall (0 : Fin 1 → ℂ) (rad k)).ultrafilter_le_nhds'
      ℱ hball_x
    exact ⟨x, tendsto_nhds_unique ((hb_diff.continuous.tendsto x).mono_left hlim) hℱ, hlim⟩
  obtain ⟨M, hM⟩ := hmain 1 4 le_rfl (by norm_num) (Fin 1 → ℂ) (Fin 4 → ℂ) inferInstance inferInstance
    (isSteinManifold_euclidean 1) (isSteinManifold_euclidean 4) b hb_diff.mdifferentiable hb_proper
  -- Exact fiber `b ⁻¹' {![0, M + 2, 0, 0]} = range (fun j : Fin (M + 1) => ![node M j])` of size `M + 1`.
  let yM : Fin 4 → ℂ := ![0, ((M + 2 : ℕ) : ℂ), 0, 0]
  let S : Set (Fin 1 → ℂ) := Set.range fun j : Fin (M + 1) => ![node M j]
  have hfib_eq : b ⁻¹' {yM} = S := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, S, mem_range]
    constructor
    · intro hbx
      have h0 : canonP (x 0) = 0 := by simpa [b, yM] using congrFun hbx 0
      have h1 : funG (x 0) = ((M + 2 : ℕ) : ℂ) := by simpa [b, yM] using congrFun hbx 1
      obtain ⟨m, j, hxj⟩ := (canonP_eq_zero_iff (x 0)).mp h0
      rw [hxj, funG_node m j] at h1
      have hmM : m = M := by have : m + 2 = M + 2 := Nat.cast_injective h1; omega
      subst hmM
      exact ⟨j, funext fun i => by fin_cases i; simpa using hxj.symm⟩
    · rintro ⟨j, rfl⟩
      have hp0 : canonP (node M j) = 0 := (canonP_eq_zero_iff _).mpr ⟨M, j, rfl⟩
      have hg0 : funG (node M j) = ((M + 2 : ℕ) : ℂ) := funG_node M j
      ext i; fin_cases i <;> simp [b, yM, hp0, hg0]
  have hcard : (b ⁻¹' {yM}).ncard = M + 1 := by
    have hinj : Function.Injective (fun j : Fin (M + 1) => (![node M j] : Fin 1 → ℂ)) :=
      fun j₁ j₂ h => Fin.ext (node_inj (by simpa using congrFun h 0)).2
    rw [hfib_eq, ncard_range_of_injective hinj, Nat.card_fin]
  have hle : M + 1 ≤ M := hcard ▸ hM yM
  omega


end OMA.P_mo_132419

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_132419.main) :=
  OMA.P_mo_132419.main_false
