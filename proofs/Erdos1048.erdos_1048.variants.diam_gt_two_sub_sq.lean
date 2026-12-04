import FormalConjectures.ErdosProblems.«1048»
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.MeanInequalities

open Set Polynomial
open scoped BigOperators ComplexConjugate

namespace Erdos1048S

private lemma sum_sq {n : ℕ} (a : Fin n → ℂ) (ha : ∑ i, a i = 0) (z : ℂ) :
    ∑ i, Complex.normSq (z - a i) = (n : ℝ) * Complex.normSq z + ∑ i, Complex.normSq (a i) := by
  have hc : ∑ i, conj (a i) = 0 := by rw [← map_sum (starRingEnd ℂ), ha, map_zero]
  have hre : ∑ i, (z * conj (a i)).re = 0 := by
    change ∑ i, Complex.reLm (z * conj (a i)) = 0
    rw [← map_sum Complex.reLm, ← Finset.mul_sum, hc, mul_zero, map_zero]
  simp only [Complex.normSq_sub z, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hre, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma disk {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (ha : ∀ i, ‖a i‖ ≤ r) :
    ∃ c : ℂ, ‖c‖ ≤ r ∧ Metric.closedBall c (Real.sqrt (1 - r ^ 2 + ‖c‖ ^ 2)) ⊆ {z | ‖∏ i, (z - a i)‖ ≤ 1} := by
  let c := (∑ i, a i) / (n : ℂ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : ‖c‖ ≤ r := by
    dsimp [c]; rw [norm_div, Complex.norm_natCast, div_le_iff₀ hnR]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ha i).trans (by simp [nsmul_eq_mul, mul_comm]))
  refine ⟨c, hc, fun z hz => ?_⟩
  let b i := a i - c
  have hb : ∑ i, b i = 0 := by simp only [b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [c]; field_simp [hnC]; ring
  have hvar : ∑ i, ‖b i‖ ^ 2 ≤ (n : ℝ) * (r ^ 2 - ‖c‖ ^ 2) := by
    have h := sum_sq b hb (-c)
    have hid i : -c - b i = -a i := by dsimp [b]; abel
    simp only [hid, Complex.normSq_eq_norm_sq, norm_neg] at h
    have hsum : ∑ i, ‖a i‖ ^ 2 ≤ (n : ℝ) * r ^ 2 :=
      (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (ha i) 2).trans (by simp [nsmul_eq_mul])
    nlinarith only [h, hsum]
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hzc : ‖z - c‖ ^ 2 ≤ 1 - r ^ 2 + ‖c‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hz 2; rwa [Real.sq_sqrt (by nlinarith [sq_nonneg ‖c‖])] at this
  have hnorm := sum_sq b hb (z - c)
  have hid i : z - c - b i = z - a i := by dsimp [b]; abel
  simp only [hid, Complex.normSq_eq_norm_sq] at hnorm
  have hsum_le : ∑ i, Complex.normSq (z - a i) ≤ n := by
    simp only [Complex.normSq_eq_norm_sq]; rw [hnorm]; nlinarith only [hvar, mul_le_mul_of_nonneg_left hzc hnR.le]
  let w : Fin n → ℝ := fun _ => (n : ℝ)⁻¹
  have hgm : (∏ i, Complex.normSq (z - a i)) ^ (n : ℝ)⁻¹ ≤ 1 := by
    rw [← Real.finsetProd_rpow Finset.univ _ fun _ _ => Complex.normSq_nonneg _]
    refine (Real.geom_mean_le_arith_mean_weighted Finset.univ w _ (fun _ _ => inv_nonneg.2 hnR.le)
      (by simp [w, nsmul_eq_mul, hnR.ne']) fun _ _ => Complex.normSq_nonneg _).trans ?_
    change ∑ i, (n : ℝ)⁻¹ * Complex.normSq (z - a i) ≤ 1
    rw [← Finset.mul_sum, inv_mul_eq_div]; exact (div_le_iff₀ hnR).2 (by simpa using hsum_le)
  have hp' : ∏ i, Complex.normSq (z - a i) ≤ 1 := by
    by_contra! hh; have := Real.rpow_lt_rpow zero_le_one hh (inv_pos.2 hnR); rw [Real.one_rpow] at this; linarith
  rw [← map_prod Complex.normSq, Complex.normSq_eq_norm_sq] at hp'
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hp')

private lemma far_side (c w : ℂ) (h : w ≠ c) {R : ℝ} (hR : 0 ≤ R) :
    ∃ u ∈ Metric.closedBall c R, dist w u = ‖w - c‖ + R := by
  have hd : 0 < ‖w - c‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  let t := R / ‖w - c‖
  refine ⟨c - t • (w - c), ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, show c - t • (w - c) - c = -(t • (w - c)) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hd.le), div_mul_cancel₀ _ hd.ne']
  · rw [dist_eq_norm, show w - (c - t • (w - c)) = (1 + t) • (w - c) by rw [add_smul, one_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + t), add_mul, one_mul, div_mul_cancel₀ _ hd.ne']

private lemma diam_wit {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) {c : ℂ} (hc : ‖c‖ ≤ r) {T : Set ℂ}
    (hball : Metric.closedBall c (Real.sqrt (1 - r ^ 2 + ‖c‖ ^ 2)) ⊆ T) {w : ℂ} (hw : w ∈ T) (hw1 : 1 < ‖w‖) :
    ∃ x ∈ T, ∃ y ∈ T, 2 - r ^ 2 < dist x y := by
  let R := Real.sqrt (1 - r ^ 2 + ‖c‖ ^ 2)
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = 1 - r ^ 2 + ‖c‖ ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg ‖c‖])
  by_cases hs : 2 * ‖c‖ ≤ r ^ 2
  · have hR : 1 + ‖c‖ - r ^ 2 ≤ R := (sq_le_sq₀ (by linarith [norm_nonneg c]) hR0).1 (by nlinarith [mul_nonneg (sub_nonneg.2 hr2) (sub_nonneg.2 hs)])
    have hwc : w ≠ c := fun h => (not_lt_of_ge (hc.trans hr1)) (h ▸ hw1)
    obtain ⟨u, hu, hdu⟩ := far_side c w hwc hR0
    have ht : ‖w‖ ≤ ‖w - c‖ + ‖c‖ := by simpa only [sub_add_cancel] using norm_add_le (w - c) c
    exact ⟨w, hw, u, hball hu, by linarith⟩
  · have hR : 1 - r ^ 2 / 2 < R := (sq_lt_sq₀ (by linarith) hR0).1 (by nlinarith)
    have hposR : 0 < R := by linarith
    let z := c + (R : ℂ)
    have hz : ‖z - c‖ = R := by rw [show z - c = (R : ℂ) by dsimp [z]; abel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR0]
    have hzc : z ≠ c := fun h => hposR.ne' (hz.symm.trans (by simp [h]))
    obtain ⟨u, hu, hdu⟩ := far_side c z hzc hR0
    exact ⟨z, hball (by rw [Metric.mem_closedBall, dist_eq_norm, hz]), u, hball hu, by linarith⟩

private lemma prod_idx {R M : Type*} [CommMonoid M] (s : Multiset R) (g : R → M) :
    (s.map g).prod = ∏ i : Fin s.toList.length, g (s.toList.get i) := by
  rw [← List.prod_ofFn]; change _ = (List.ofFn (g ∘ s.toList.get)).prod; rw [← List.map_ofFn, List.ofFn_get]; simp

private lemma strict_int (f : ℂ[X]) {x z : ℂ} (hz : z ∈ connectedComponentIn (Erdos1043.levelSet f) x)
    (h : ‖f.eval z‖ < 1) : z ∈ interior (connectedComponentIn (Erdos1043.levelSet f) x) := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_lt f.continuous.norm continuous_const) z h
  rw [connectedComponentIn_eq hz]
  exact mem_interior.2 ⟨Metric.ball z ε, (convex_ball z ε).isPreconnected.subset_connectedComponentIn
    (Metric.mem_ball_self hε) fun w hw => (show ‖f.eval w‖ < 1 from hb hw).le, Metric.isOpen_ball, Metric.mem_ball_self hε⟩

private lemma escapes (f : ℂ[X]) (hf : f.Monic) (hn : 0 < f.natDegree) (hr : ∀ z ∈ f.roots, ‖z‖ ≤ 1)
    (hne : f ≠ X ^ f.natDegree) : ∃ w ∈ connectedComponentIn (Erdos1043.levelSet f) 0, 1 < ‖w‖ := by
  classical
  let S := Erdos1043.levelSet f; let K := connectedComponentIn S (0 : ℂ)
  let L := f.roots.toList; let a : Fin L.length → ℂ := L.get
  have hL : L.length = f.natDegree := by simpa [L] using (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
  have hrm i : ‖a i‖ ≤ 1 := hr (a i) (Multiset.mem_toList.1 (List.get_mem L i))
  have hfFact : f = ∏ i, (X - C (a i)) := ((IsAlgClosed.splits f).eq_prod_roots_of_monic hf).trans (prod_idx _ _)
  have hfEval z : f.eval z = ∏ i, (z - a i) := by conv_lhs => rw [hfFact]; simp [eval_prod]
  have hnorm0 : ‖f.eval 0‖ = ∏ i, ‖a i‖ := by simp [hfEval, norm_prod]
  have h0 : (0 : ℂ) ∈ S := by change ‖f.eval 0‖ ≤ 1; rw [hnorm0]; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => hrm i
  have h0K : (0 : ℂ) ∈ K := mem_connectedComponentIn h0
  have hKcl : IsClosed K := closure_subset_iff_isClosed.1 <|
    (isConnected_connectedComponentIn_iff.2 h0).isPreconnected.closure.subset_connectedComponentIn (subset_closure h0K)
      (closure_minimal (connectedComponentIn_subset S _) (isClosed_le f.continuous.norm continuous_const))
  by_contra! hKn
  have hKu : K ⊆ Metric.closedBall (0 : ℂ) 1 := fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hKn z hz
  have hsr {z : ℂ} (hz : z ∈ K) (h0' : f.eval z = 0) : ‖z‖ < 1 := by
    have hb := interior_mono hKu (strict_int f hz (by simp [h0']))
    rw [interior_closedBall _ one_ne_zero] at hb; simpa [Metric.mem_ball, dist_zero_right] using hb
  have hSc : IsCompact S := by
    simpa only [S, Erdos1043.levelSet, Metric.closedBall, dist_zero_right, preimage_setOf_eq] using
      (f.isProperMap_eval (natDegree_pos_iff_degree_pos.1 hn)).isCompact_preimage (isCompact_closedBall (0 : ℂ) 1)
  have hmapf : IsOpenMap f.eval := by
    rcases AnalyticOnNhd.is_constant_or_isOpenMap (fun w _ => f.differentiable.analyticAt w) with ⟨w, heq⟩ | hopen
    · have hp : f = C w := Polynomial.funext fun v => by simpa using heq v
      rw [hp, natDegree_C] at hn; omega
    · exact hopen
  have hroot : ∃ r ∈ K, f.eval r = 0 := by
    let : CompactSpace S := isCompact_iff_compactSpace.1 hSc
    let x : S := ⟨0, h0⟩; let F : S → ℂ := fun y => f.eval y.1
    have hF : Continuous F := f.continuous.comp continuous_subtype_val
    have hcl (U : Set S) (hU : IsClopen U) (hxU : x ∈ U) : ((F ⁻¹' {0}) ∩ U).Nonempty := by
      obtain ⟨m, hm, hmin⟩ := hU.1.isCompact.exists_isMinOn ⟨x, hxU⟩ hF.norm.continuousOn
      by_cases hm0 : F m = 0
      · exact ⟨m, hm0, hm⟩
      obtain ⟨V, hV, hEq⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hU.2
      have hcl' : F m ∈ closure (Metric.ball (0 : ℂ) ‖F m‖) := by rw [closure_ball _ (norm_pos_iff.2 hm0).ne', Metric.mem_closedBall, dist_zero_right]
      obtain ⟨_, ⟨v, hvV, rfl⟩, hwi⟩ := mem_closure_iff.1 hcl' (f.eval '' V) (hmapf V hV) ⟨m.1, by rw [← hEq] at hm; exact hm, rfl⟩
      have hvlt : ‖f.eval v‖ < ‖F m‖ := by simpa [Metric.mem_ball, dist_zero_right] using hwi
      exact ((not_lt_of_ge (hmin (show (⟨v, hvlt.le.trans m.2⟩ : S) ∈ U from by rw [← hEq]; exact hvV))) hvlt).elim
    obtain ⟨r, hrZ, hrC⟩ := ((isClosed_singleton.preimage hF).isCompact).inter_iInter_nonempty
      (fun i : {U : Set S // IsClopen U ∧ x ∈ U} => i.1) (fun i => i.2.1.1) fun t =>
      hcl _ (isClopen_biInter_finset fun i _ => i.2.1) (mem_iInter₂.2 fun i _ => i.2.2)
    rw [← connectedComponent_eq_iInter_isClopen] at hrC
    exact ⟨r.1, by change r.1 ∈ connectedComponentIn S 0; rw [connectedComponentIn_eq_image h0]; exact ⟨r, hrC, rfl⟩, hrZ⟩
  obtain ⟨r, hrK, hr0⟩ := hroot
  obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.1 (Multiset.mem_toList.2 ((mem_roots hf.ne_zero).2 hr0))
  have h0int : (0 : ℂ) ∈ interior K := strict_int f h0K <| by
    rw [hnorm0, ← Finset.mul_prod_erase Finset.univ (fun i => ‖a i‖) (Finset.mem_univ i₀)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => hrm i)).trans_lt
      (show ‖a i₀‖ < 1 by change ‖L.get i₀‖ < 1; rw [hi₀]; exact hsr hrK hr0)
  let g : ℂ[X] := ∏ i, (1 - C (conj (a i)) * X)
  have hgEval z : g.eval z = ∏ i, (1 - conj (a i) * z) := by simp [g, eval_prod]
  have hge z (hz : z ∈ K) : ‖f.eval z‖ ≤ ‖g.eval z‖ := by
    rw [hfEval, hgEval, norm_prod, norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
    have hEq : ‖1 - conj (a i) * z‖ ^ 2 - ‖z - a i‖ ^ 2 = (1 - ‖a i‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]; ring
    have ha2 : ‖a i‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hrm i) 2
    have hz2 : ‖z‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hKn z hz) 2
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [mul_nonneg (sub_nonneg.2 ha2) (sub_nonneg.2 hz2)])
  have hgNz z (hz : z ∈ K) : g.eval z ≠ 0 := fun hgEq => by
    have hlt := hsr hz (by simpa [hgEq] using hge z hz)
    rw [hgEval, Finset.prod_eq_zero_iff] at hgEq; obtain ⟨i, _, hi⟩ := hgEq
    have hn1 := congrArg norm (sub_eq_zero.1 hi).symm; rw [norm_mul, Complex.norm_conj, norm_one] at hn1
    nlinarith [mul_le_mul_of_nonneg_right (hrm i) (norm_nonneg z)]
  have hgBig z (hz : z ∈ K) : 1 ≤ ‖g.eval z‖ := by
    have hdiff : DiffContOnCl ℂ (fun w : ℂ => (g.eval w)⁻¹) K := by
      apply DifferentiableOn.diffContOnCl; rw [hKcl.closure_eq]; exact g.differentiable.differentiableOn.inv hgNz
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_closedBall.subset hKu) hdiff (C := 1)
      (fun w hw => by
        have hwK : w ∈ K := hKcl.closure_eq ▸ frontier_subset_closure hw
        have hfGe : 1 ≤ ‖f.eval w‖ := by by_contra! hlt; exact hw.2 (strict_int f hwK hlt)
        rw [norm_inv]; exact inv_le_one_of_one_le₀ (hfGe.trans (hge w hwK))) (subset_closure hz)
    rw [norm_inv] at hle; exact (inv_le_one₀ (norm_pos_iff.2 (hgNz z hz))).1 hle
  obtain ⟨j, hj⟩ : ∃ i, a i ≠ 0 := by by_contra! hall; apply hne; rw [hfFact]; simp [hall, hL]
  have hg0 : g.eval 0 = 1 := by simp [hgEval]
  have hgZ : g.eval (conj (a j))⁻¹ = 0 := by rw [hgEval]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [show conj (a j) ≠ 0 by simpa using hj])
  rcases AnalyticOnNhd.is_constant_or_isOpenMap (fun z _ => g.differentiable.analyticAt z) with ⟨c, hconst⟩ | hmap
  · exact one_ne_zero (hg0.symm.trans ((hconst 0).trans ((hconst (conj (a j))⁻¹).symm.trans hgZ)))
  · have hcl : (1 : ℂ) ∈ closure (Metric.ball 0 1) := by rw [closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_zero_right, norm_one]
    obtain ⟨_, ⟨z, hz, rfl⟩, hwb⟩ := mem_closure_iff.1 hcl (g.eval '' interior K) (hmap _ isOpen_interior) ⟨0, h0int, hg0⟩
    exact (not_lt_of_ge (hgBig z (interior_subset hz))) (by simpa [Metric.mem_ball, dist_zero_right] using hwb)

end Erdos1048S

theorem OMA.solution : type_of% @Erdos1048.erdos_1048.variants.diam_gt_two_sub_sq := by
  open Erdos1048S in
  intro r hr₀ hr₁ f hf hd hroots
  have hr : 0 < r := by have : 1 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num); linarith
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hn : 0 < f.natDegree := by rw [degree_eq_natDegree hf.ne_zero] at hd; exact Nat.succ_le_iff.1 (by exact_mod_cast hd : 1 ≤ f.natDegree)
  let S := Erdos1043.levelSet f; let K := connectedComponentIn S (0 : ℂ)
  change ENNReal.ofReal (2 - r ^ 2) < Metric.ediam K
  have finish {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) (hxy : 2 - r ^ 2 < dist x y) : ENNReal.ofReal (2 - r ^ 2) < Metric.ediam K :=
    lt_of_lt_of_le (by rw [edist_dist]; exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hxy, by linarith⟩) (Metric.edist_le_ediam_of_mem hx hy)
  by_cases heq : f = X ^ f.natDegree
  · have hC : Metric.closedBall (0 : ℂ) 1 ⊆ K := Metric.isPreconnected_closedBall.subset_connectedComponentIn
      (Metric.mem_closedBall_self zero_le_one) fun z hz => by
        change ‖f.eval z‖ ≤ 1; rw [heq, eval_pow, eval_X, norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
    refine finish (x := 1) (y := -1) (hC (by simp [Metric.mem_closedBall, dist_zero_right])) (hC (by simp [Metric.mem_closedBall, dist_zero_right])) ?_
    have : dist (1 : ℂ) (-1) = 2 := by rw [dist_eq_norm, show (1 : ℂ) - (-1) = ((2 : ℝ) : ℂ) by push_cast; ring]; norm_num
    linarith [sq_pos_of_pos hr]
  · let L := f.roots.toList; let a : Fin L.length → ℂ := L.get
    have hL : L.length = f.natDegree := by simpa [L] using (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
    have hfFact : f = ∏ i, (X - C (a i)) := ((IsAlgClosed.splits f).eq_prod_roots_of_monic hf).trans (prod_idx _ _)
    have hfEval z : f.eval z = ∏ i, (z - a i) := by conv_lhs => rw [hfFact]; simp [eval_prod]
    obtain ⟨c, hc, hdisk⟩ := disk (hL.symm ▸ hn) a hr.le hr₁ fun i => hroots (a i) (Multiset.mem_toList.1 (List.get_mem L i))
    let R := Real.sqrt (1 - r ^ 2 + ‖c‖ ^ 2)
    have hrc : ‖c‖ ≤ R := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 (by rw [Real.sq_sqrt (by nlinarith [sq_nonneg ‖c‖])]; linarith)
    have hBK : Metric.closedBall c R ⊆ K := Metric.isPreconnected_closedBall.subset_connectedComponentIn
      (by simpa only [Metric.mem_closedBall, dist_zero_left] using hrc) fun z hz => by change ‖f.eval z‖ ≤ 1; rw [hfEval]; exact hdisk hz
    obtain ⟨w, hw, hw1⟩ := escapes f hf hn (fun z hz => (hroots z hz).trans hr₁) heq
    obtain ⟨x, hx, y, hy, hxy⟩ := diam_wit hr.le hr₁ hc hBK hw hw1
    exact finish hx hy hxy
