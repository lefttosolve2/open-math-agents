import OMAStatements.S_mo_472391

-- Disproof of MathOverflow 472391 against waiting NO_RIVAL PR 119571 (mod 9 = 6, verified faithful).
-- Counterexample in dimension n = 1 with k = 1/2 on Omega = (0, 1):
--   1. K subset [0, 1] is the 1/4-Cantor set: H^1(K) = 0 and H^(1/2)(K) >= 1/2 > 0.
--   2. C9 subset [0, 1] is the 1/9-Cantor set: H^d(C9) = 0 for all d >= 1/2, with continuous
--      staircase phi : R -> R (phi = 0 on (-inf, 0], phi = 1 on [1, inf), locally constant
--      on (0, 1) \ C9).
--   3. g : R -> R glues rescaled copies of phi on each interval [1/(m+1), 1/m] (m >= 1), so
--      g is continuous, g(1/m) = 1/m, |g(u) - u| <= 2*u^2 on [0, 1], and g is locally constant
--      outside a countable union E_g of singletons and affine copies of C9 (H^d(E_g) = 0 for d >= 1/2).
--   4. fReal : R -> R equals id on K and symmetric copies of g on each complementary open gap
--      (gapL w, gapR w) of K (matching at the midpoint gapM w because half-width = 1/4^(n+1)).
--      Then fReal is continuous on (0, 1), HasDerivAt fReal 1 x for all x in K cap (0, 1),
--      and HasDerivAt fReal 0 y for all y in (0, 1) \ (K U E) where H^(1/2)(E) = H^1(E) = 0.
--   5. Pushing along the canonical linear isometry e1 : Euclidean 1 =i R gives
--      eLpNormEssSup (fderiv R f) (H^1.restrict Omega) = 0, while
--      eLpNormEssSup (fderiv R f) (H^(1/2).restrict Omega) >= 1 > 0.

namespace Mo472391Disproof

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

section IsometryE1

noncomputable def e1 : OMA.S_mo_472391.Euclidean 1 ≃ᵢ ℝ where
  toFun x := x 0
  invFun t := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => t)
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg]

noncomputable def e1L : OMA.S_mo_472391.Euclidean 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by
      have h := e1.dist_eq x 0
      have hz : e1 0 = 0 := rfl
      rw [hz, dist_zero_right, dist_zero_right] at h
      change ‖e1 x‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact h.le)

lemma e1L_apply (x : OMA.S_mo_472391.Euclidean 1) : e1L x = e1 x := rfl

lemma opNorm_e1L : ‖e1L‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have h := e1.dist_eq x 0
    have hz : e1 0 = 0 := rfl
    rw [hz, dist_zero_right, dist_zero_right] at h
    rw [one_mul, e1L_apply]
    exact le_of_eq h
  · have h1 := e1L.le_opNorm (e1.symm 1)
    have hnorm : ‖e1.symm 1‖ = 1 := by
      have h := e1.dist_eq (e1.symm 1) 0
      have hz : e1 0 = 0 := rfl
      rw [e1.apply_symm_apply, hz, dist_zero_right, dist_zero_right] at h
      simpa using h.symm
    have hval : ‖e1L (e1.symm 1)‖ = 1 := by
      rw [e1L_apply, e1.apply_symm_apply]
      norm_num
    rw [hnorm, hval, mul_one] at h1
    exact h1

lemma hasFDerivAt_comp_e1 {f : ℝ → ℝ} {c : ℝ} {x : OMA.S_mo_472391.Euclidean 1}
    (hf : HasDerivAt f c (e1 x)) :
    HasFDerivAt (fun y => f (e1 y)) (c • e1L) x := by
  have h1 : HasFDerivAt (fun y => f (e1L y))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c).comp e1L) x :=
    hf.hasFDerivAt.comp x e1L.hasFDerivAt
  have heq : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c).comp e1L = c • e1L := by
    ext v
    simp [mul_comm]
  rw [heq] at h1
  exact h1

lemma fderiv_comp_e1_norm {f : ℝ → ℝ} {c : ℝ} {x : OMA.S_mo_472391.Euclidean 1}
    (hf : HasDerivAt f c (e1 x)) :
    ‖fderiv ℝ (fun y => f (e1 y)) x‖ = |c| := by
  rw [(hasFDerivAt_comp_e1 hf).fderiv, norm_smul, Real.norm_eq_abs, opNorm_e1L, mul_one]

end IsometryE1

section Cantor9

noncomputable def left9 {n : ℕ} (w : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if w i then 8 / (9 : ℝ) ^ (i.1 + 1) else 0

def I9 {n : ℕ} (w : Fin n → Bool) : Set ℝ :=
  Icc (left9 w) (left9 w + 1 / (9 : ℝ) ^ n)

def U9 (n : ℕ) : Set ℝ :=
  ⋃ w : Fin n → Bool, I9 w

def C9 : Set ℝ := ⋂ n : ℕ, U9 n

lemma left9_cons {n : ℕ} (b : Bool) (w : Fin n → Bool) :
    left9 (Fin.cons b w) = (if b then 8 / 9 else 0) + (1 / 9 : ℝ) * left9 w := by
  unfold left9
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, zero_add, pow_one, Fin.val_succ,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases w i <;> simp [pow_succ] <;> ring

lemma mem_U9_zero (x : ℝ) : x ∈ U9 0 ↔ x ∈ Icc (0 : ℝ) 1 := by
  unfold U9 I9 left9
  simp

lemma mem_U9_succ (n : ℕ) (x : ℝ) :
    x ∈ U9 (n + 1) ↔ 9 * x ∈ U9 n ∨ 9 * x - 8 ∈ U9 n := by
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, hx⟩
    let w' : Fin n → Bool := fun i => w i.succ
    have hw : w = Fin.cons (w 0) w' := by
      ext i
      refine Fin.cases rfl (fun _ => rfl) i
    rw [hw] at hx
    rcases hx with ⟨hlo, hhi⟩
    rw [left9_cons] at hlo hhi
    cases h0 : w 0
    · left
      rw [h0] at hlo hhi
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hlo hhi
      refine mem_iUnion.mpr ⟨w', ?_, ?_⟩
      · linarith
      · have hpow : (1 / (9 : ℝ) ^ (n + 1)) = (1 / 9 : ℝ) * (1 / (9 : ℝ) ^ n) := by
          rw [pow_succ]; ring
        rw [hpow] at hhi
        linarith
    · right
      rw [h0] at hlo hhi
      simp only [↓reduceIte] at hlo hhi
      refine mem_iUnion.mpr ⟨w', ?_, ?_⟩
      · linarith
      · have hpow : (1 / (9 : ℝ) ^ (n + 1)) = (1 / 9 : ℝ) * (1 / (9 : ℝ) ^ n) := by
          rw [pow_succ]; ring
        rw [hpow] at hhi
        linarith
  · rintro (hx | hx)
    · obtain ⟨w', hlo, hhi⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨Fin.cons false w', ?_, ?_⟩
      · rw [left9_cons]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; linarith
      · rw [left9_cons]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        have hpow : (1 / (9 : ℝ) ^ (n + 1)) = (1 / 9 : ℝ) * (1 / (9 : ℝ) ^ n) := by
          rw [pow_succ]; ring
        rw [hpow]; linarith
    · obtain ⟨w', hlo, hhi⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨Fin.cons true w', ?_, ?_⟩
      · rw [left9_cons]; simp only [↓reduceIte]; linarith
      · rw [left9_cons]; simp only [↓reduceIte]
        have hpow : (1 / (9 : ℝ) ^ (n + 1)) = (1 / 9 : ℝ) * (1 / (9 : ℝ) ^ n) := by
          rw [pow_succ]; ring
        rw [hpow]; linarith

lemma zero_mem_U9 (n : ℕ) : (0 : ℝ) ∈ U9 n := by
  induction n with
  | zero => rw [mem_U9_zero]; norm_num
  | succ n ih => rw [mem_U9_succ]; left; simpa using ih

lemma one_mem_U9 (n : ℕ) : (1 : ℝ) ∈ U9 n := by
  induction n with
  | zero => rw [mem_U9_zero]; norm_num
  | succ n ih => rw [mem_U9_succ]; right; norm_num; exact ih

noncomputable def step9 (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * h (9 * x) + (1 / 2 : ℝ) * h (9 * x - 8)

noncomputable def phiSeq : ℕ → ℝ → ℝ
  | 0, x => max 0 (min 1 x)
  | n + 1, x => step9 (phiSeq n) x

lemma phiSeq_props : ∀ n : ℕ,
    Continuous (phiSeq n) ∧
    (∀ x ≤ 0, phiSeq n x = 0) ∧
    (∀ x ≥ 1, phiSeq n x = 1) ∧
    (∀ x, 0 ≤ phiSeq n x ∧ phiSeq n x ≤ 1) := by
  intro n
  induction n with
  | zero =>
    refine ⟨continuous_const.max (continuous_const.min continuous_id), ?_, ?_, ?_⟩
    · intro x hx
      simp only [phiSeq, max_eq_left_iff, min_le_iff]
      exact Or.inr hx
    · intro x hx
      simp only [phiSeq, min_eq_left hx, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    · intro x
      refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  | succ n ih =>
    rcases ih with ⟨hc, h0, h1, hbd⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Continuous (fun x => (1 / 2 : ℝ) * phiSeq n (9 * x) + (1 / 2 : ℝ) * phiSeq n (9 * x - 8))
      exact (continuous_const.mul (hc.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (hc.comp ((continuous_const.mul continuous_id).sub continuous_const)))
    · intro x hx
      unfold phiSeq step9
      rw [h0 (9 * x) (by linarith), h0 (9 * x - 8) (by linarith)]
      ring
    · intro x hx
      unfold phiSeq step9
      rw [h1 (9 * x) (by linarith), h1 (9 * x - 8) (by linarith)]
      ring
    · intro x
      unfold phiSeq step9
      have hb1 := hbd (9 * x)
      have hb2 := hbd (9 * x - 8)
      constructor <;> linarith

lemma phiSeq_diff_le (n : ℕ) (x : ℝ) :
    |phiSeq (n + 1) x - phiSeq n x| ≤ (1 / 2 : ℝ) ^ n := by
  induction n generalizing x with
  | zero =>
    have h0 := (phiSeq_props 0).2.2.2 x
    have h1 := (phiSeq_props 1).2.2.2 x
    rw [pow_zero, abs_le]
    constructor <;> linarith
  | succ n ih =>
    unfold phiSeq step9
    by_cases hx : x ≤ 1 / 9
    · have ha : phiSeq (n + 1) (9 * x - 8) = 0 := (phiSeq_props (n + 1)).2.1 _ (by linarith)
      have hb : phiSeq n (9 * x - 8) = 0 := (phiSeq_props n).2.1 _ (by linarith)
      rw [ha, hb]
      have hrew : (1 / 2 : ℝ) * phiSeq (n + 1) (9 * x) + (1 / 2 : ℝ) * 0 -
          ((1 / 2 : ℝ) * phiSeq n (9 * x) + (1 / 2 : ℝ) * 0) =
          (1 / 2 : ℝ) * (phiSeq (n + 1) (9 * x) - phiSeq n (9 * x)) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_succ']
      exact mul_le_mul_of_nonneg_left (ih (9 * x)) (by norm_num)
    · have ha : phiSeq (n + 1) (9 * x) = 1 := (phiSeq_props (n + 1)).2.2.1 _ (by linarith)
      have hb : phiSeq n (9 * x) = 1 := (phiSeq_props n).2.2.1 _ (by linarith)
      rw [ha, hb]
      have hrew : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * phiSeq (n + 1) (9 * x - 8) -
          ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * phiSeq n (9 * x - 8)) =
          (1 / 2 : ℝ) * (phiSeq (n + 1) (9 * x - 8) - phiSeq n (9 * x - 8)) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_succ']
      exact mul_le_mul_of_nonneg_left (ih (9 * x - 8)) (by norm_num)

lemma phiSeq_cauchy_bound {m n : ℕ} (hmn : n ≤ m) (x : ℝ) :
    |phiSeq m x - phiSeq n x| ≤ 2 * (1 / 2 : ℝ) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hsum : |phiSeq (n + k) x - phiSeq n x| ≤ ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (n + j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      have htri : |phiSeq (n + k + 1) x - phiSeq n x| ≤
          |phiSeq (n + k + 1) x - phiSeq (n + k) x| + |phiSeq (n + k) x - phiSeq n x| := by
        simpa [sub_add_sub_cancel] using abs_add_le (phiSeq (n + k + 1) x - phiSeq (n + k) x)
          (phiSeq (n + k) x - phiSeq n x)
      linarith [ih (Nat.le_add_right n k), phiSeq_diff_le (n + k) x]
  have hgeom : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (n + j) ≤ 2 * (1 / 2 : ℝ) ^ n := by
    have hfac : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (n + j) =
        (1 / 2 : ℝ) ^ n * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => pow_add _ _ _
    rw [hfac, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    have hle : ((1 / 2 : ℝ) ^ k - 1) / ((1 / 2 : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff_of_neg (by norm_num)]; linarith
    nlinarith
  exact hsum.trans hgeom

noncomputable def phi (x : ℝ) : ℝ := limUnder atTop (fun n => phiSeq n x)

lemma tendsto_phiSeq (x : ℝ) : Tendsto (fun n => phiSeq n x) atTop (𝓝 (phi x)) := by
  have hcauchy : CauchySeq (fun n => phiSeq n x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 2 by linarith)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    rcases le_total n m with hnm | hmn
    · have h1 := phiSeq_cauchy_bound hnm x
      have h2 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      linarith
    · rw [abs_sub_comm]
      have h1 := phiSeq_cauchy_bound hmn x
      have h2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      linarith
  exact hcauchy.tendsto_limUnder

lemma tendstoUniformly_phiSeq : TendstoUniformly phiSeq phi atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 4 by linarith)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn x => ?_⟩
  rw [dist_comm, Real.dist_eq]
  have hbound : |phi x - phiSeq n x| ≤ 2 * (1 / 2 : ℝ) ^ n := by
    have hlim : Tendsto (fun m => |phiSeq m x - phiSeq n x|) atTop (𝓝 |phi x - phiSeq n x|) :=
      ((tendsto_phiSeq x).sub tendsto_const_nhds).abs
    refine le_of_tendsto hlim ?_
    refine Filter.eventually_atTop.mpr ⟨n, fun m hm => phiSeq_cauchy_bound hm x⟩
  have h2 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  rw [abs_sub_comm]
  linarith

lemma continuous_phi : Continuous phi :=
  tendstoUniformly_phiSeq.continuous (Filter.Eventually.of_forall fun n => (phiSeq_props n).1).frequently

lemma phi_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : phi x = 0 := by
  have h := tendsto_phiSeq x
  have h0 : Tendsto (fun n => phiSeq n x) atTop (𝓝 0) := by
    simpa only [(phiSeq_props _).2.1 x hx] using tendsto_const_nhds (x := (0 : ℝ)) (f := atTop)
  exact tendsto_nhds_unique h h0

lemma phi_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : phi x = 1 := by
  have h := tendsto_phiSeq x
  have h1 : Tendsto (fun n => phiSeq n x) atTop (𝓝 1) := by
    simpa only [(phiSeq_props _).2.2.1 x hx] using tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)
  exact tendsto_nhds_unique h h1

lemma phi_bounds (x : ℝ) : 0 ≤ phi x ∧ phi x ≤ 1 := by
  refine ⟨ge_of_tendsto (tendsto_phiSeq x) (Filter.Eventually.of_forall fun n => (phiSeq_props n).2.2.2 x |>.1),
    le_of_tendsto (tendsto_phiSeq x) (Filter.Eventually.of_forall fun n => (phiSeq_props n).2.2.2 x |>.2)⟩

lemma phi_fixed (x : ℝ) : phi x = (1 / 2 : ℝ) * phi (9 * x) + (1 / 2 : ℝ) * phi (9 * x - 8) := by
  have h1 : Tendsto (fun n => phiSeq (n + 1) x) atTop (𝓝 (phi x)) :=
    (tendsto_phiSeq x).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => step9 (phiSeq n) x) atTop
      (𝓝 ((1 / 2 : ℝ) * phi (9 * x) + (1 / 2 : ℝ) * phi (9 * x - 8))) :=
    ((tendsto_phiSeq (9 * x)).const_mul (1 / 2 : ℝ)).add
      ((tendsto_phiSeq (9 * x - 8)).const_mul (1 / 2 : ℝ))
  exact tendsto_nhds_unique h1 h2

lemma phi_locally_const_of_not_mem_U9 :
    ∀ (n : ℕ) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 → x ∉ U9 n →
      ∃ δ > 0, ∀ t, |t - x| < δ → phi t = phi x := by
  intro n
  induction n with
  | zero =>
    intro x hx hnot
    exact absurd ⟨hx.1.le, hx.2.le⟩ ((mem_U9_zero x).not.mp hnot)
  | succ n ih =>
    intro x hx hnot
    rw [mem_U9_succ, not_or] at hnot
    rcases hnot with ⟨hnot1, hnot2⟩
    have hne1 : x ≠ 1 / 9 := by
      rintro rfl
      exact hnot1 (by norm_num; exact one_mem_U9 n)
    have hne8 : x ≠ 8 / 9 := by
      rintro rfl
      exact hnot2 (by norm_num; exact zero_mem_U9 n)
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · obtain ⟨δ, hδ, hconst⟩ := ih (9 * x) ⟨by linarith [hx.1], by linarith⟩ hnot1
      refine ⟨min (δ / 9) ((1 / 9 - x) / 2), lt_min (by positivity) (by linarith), fun t ht => ?_⟩
      have ht1 : |9 * t - 9 * x| < δ := by
        have h1 : |t - x| < δ / 9 := lt_of_lt_of_le ht (min_le_left _ _)
        rw [show 9 * t - 9 * x = 9 * (t - x) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
        linarith
      have ht2 : t < 1 / 9 := by
        have h2 : |t - x| < (1 / 9 - x) / 2 := lt_of_lt_of_le ht (min_le_right _ _)
        linarith [(abs_lt.mp h2).2]
      rw [phi_fixed t, phi_fixed x, phi_zero_of_nonpos (by linarith : 9 * t - 8 ≤ 0),
        phi_zero_of_nonpos (by linarith : 9 * x - 8 ≤ 0), hconst (9 * t) ht1]
    · rcases lt_or_gt_of_ne hne8 with hlt8 | hgt8
      · refine ⟨min (x - 1 / 9) (8 / 9 - x), lt_min (by linarith) (by linarith), fun t ht => ?_⟩
        have htl : 1 / 9 < t := by
          have h1 : |t - x| < x - 1 / 9 := lt_of_lt_of_le ht (min_le_left _ _)
          linarith [(abs_lt.mp h1).1]
        have htr : t < 8 / 9 := by
          have h2 : |t - x| < 8 / 9 - x := lt_of_lt_of_le ht (min_le_right _ _)
          linarith [(abs_lt.mp h2).2]
        rw [phi_fixed t, phi_fixed x,
          phi_one_of_one_le (by linarith : 1 ≤ 9 * t),
          phi_one_of_one_le (by linarith : 1 ≤ 9 * x),
          phi_zero_of_nonpos (by linarith : 9 * t - 8 ≤ 0),
          phi_zero_of_nonpos (by linarith : 9 * x - 8 ≤ 0)]
      · obtain ⟨δ, hδ, hconst⟩ := ih (9 * x - 8) ⟨by linarith, by linarith [hx.2]⟩ hnot2
        refine ⟨min (δ / 9) ((x - 8 / 9) / 2), lt_min (by positivity) (by linarith), fun t ht => ?_⟩
        have ht1 : |(9 * t - 8) - (9 * x - 8)| < δ := by
          have h1 : |t - x| < δ / 9 := lt_of_lt_of_le ht (min_le_left _ _)
          rw [show (9 * t - 8) - (9 * x - 8) = 9 * (t - x) by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 9)]
          linarith
        have ht2 : 8 / 9 < t := by
          have h2 : |t - x| < (x - 8 / 9) / 2 := lt_of_lt_of_le ht (min_le_right _ _)
          linarith [(abs_lt.mp h2).1]
        rw [phi_fixed t, phi_fixed x, phi_one_of_one_le (by linarith : 1 ≤ 9 * t),
          phi_one_of_one_le (by linarith : 1 ≤ 9 * x), hconst (9 * t - 8) ht1]

lemma phi_locally_const_outside_C9 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hnot : x ∉ C9) :
    ∃ δ > 0, ∀ t, |t - x| < δ → phi t = phi x := by
  simp only [C9, mem_iInter, not_forall] at hnot
  obtain ⟨n, hn⟩ := hnot
  exact phi_locally_const_of_not_mem_U9 n x hx hn

end Cantor9

section HarmonicStaircase

noncomputable def g (u : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else if 1 ≤ u then 1
  else
    let m : ℕ := Nat.floor (1 / u)
    let a : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    let b : ℝ := 1 / (m : ℝ)
    a + (b - a) * phi ((u - a) / (b - a))

lemma g_of_nonpos {u : ℝ} (hu : u ≤ 0) : g u = 0 := by
  unfold g; rw [if_pos hu]

lemma g_of_one_le {u : ℝ} (hu : 1 ≤ u) : g u = 1 := by
  unfold g; rw [if_neg (by linarith), if_pos hu]

lemma g_eq_on_interval {m : ℕ} (hm : 1 ≤ m) {u : ℝ}
    (hlo : 1 / ((m + 1 : ℕ) : ℝ) < u) (hhi : u ≤ 1 / (m : ℝ)) :
    g u = 1 / ((m + 1 : ℕ) : ℝ) +
      (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) *
        phi ((u - 1 / ((m + 1 : ℕ) : ℝ)) / (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hu_pos : 0 < u := lt_trans (by positivity) hlo
  by_cases hu1 : 1 ≤ u
  · have hm1 : m = 1 := by
      have h1 : (1 : ℝ) ≤ 1 / (m : ℝ) := hu1.trans hhi
      have h2 : (m : ℝ) ≤ 1 := by rwa [le_div_iff₀ hm_pos, one_mul] at h1
      have h3 : m ≤ 1 := by exact_mod_cast h2
      omega
    subst hm1
    have hu_eq : u = 1 := le_antisymm (by simpa using hhi) hu1
    subst hu_eq
    rw [g_of_one_le le_rfl]
    norm_num [phi_one_of_one_le le_rfl]
  · unfold g
    rw [if_neg (not_le.mpr hu_pos), if_neg hu1]
    have hfl : Nat.floor (1 / u) = m := by
      rw [Nat.floor_eq_iff (by positivity)]
      constructor
      · rwa [le_div_iff₀ hu_pos, ← le_div_iff₀' hm_pos]
      · rw [div_lt_iff₀ hu_pos]
        have hlt := (div_lt_iff₀ hm1_pos).mp hlo
        simpa [mul_comm] using hlt
    simp only [hfl]

lemma g_inv_nat {m : ℕ} (hm : 1 ≤ m) : g (1 / (m : ℝ)) = 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hlt : 1 / ((m + 1 : ℕ) : ℝ) < 1 / (m : ℝ) := by
    rw [div_lt_div_iff₀ hm1_pos hm_pos]
    push_cast; linarith
  rw [g_eq_on_interval hm hlt le_rfl]
  have hne : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) ≠ 0 := by linarith
  rw [div_self hne, phi_one_of_one_le le_rfl]
  ring

lemma g_sub_abs_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |g u - u| ≤ 2 * u ^ 2 := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · rw [g_of_nonpos le_rfl]; norm_num
  rcases eq_or_lt_of_le hu1 with rfl | hu_lt
  · rw [g_of_one_le le_rfl]; norm_num
  let m : ℕ := Nat.floor (1 / u)
  have h1u : 1 < 1 / u := (one_lt_div hu_pos).mpr hu_lt
  have hm : 1 ≤ m := Nat.le_floor (by simpa using h1u.le)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hle_m : (m : ℝ) ≤ 1 / u := Nat.floor_le (by positivity)
  have hlt_m1 : 1 / u < ((m + 1 : ℕ) : ℝ) := by
    dsimp only [m]; push_cast; exact Nat.lt_floor_add_one (1 / u)
  have hlo : 1 / ((m + 1 : ℕ) : ℝ) < u := by
    rw [div_lt_iff₀ hm1_pos]
    have := (div_lt_iff₀ hu_pos).mp hlt_m1
    linarith
  have hhi : u ≤ 1 / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    have := (le_div_iff₀ hu_pos).mp hle_m
    linarith
  rw [g_eq_on_interval hm hlo hhi]
  have hdiff_pos : 0 < 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by linarith
  have hpb := phi_bounds ((u - 1 / ((m + 1 : ℕ) : ℝ)) / (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)))
  have hg_lo : 1 / ((m + 1 : ℕ) : ℝ) ≤
      1 / ((m + 1 : ℕ) : ℝ) + (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) *
        phi ((u - 1 / ((m + 1 : ℕ) : ℝ)) / (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))) := by
    nlinarith [hpb.1]
  have hg_hi : 1 / ((m + 1 : ℕ) : ℝ) + (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) *
      phi ((u - 1 / ((m + 1 : ℕ) : ℝ)) / (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))) ≤
      1 / (m : ℝ) := by
    nlinarith [hpb.2]
  have habs : |1 / ((m + 1 : ℕ) : ℝ) + (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) *
      phi ((u - 1 / ((m + 1 : ℕ) : ℝ)) / (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))) - u| ≤
      1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  have hba : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) ≤ 2 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
    have heq : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
      field_simp [hm_pos.ne', hm1_pos.ne']
      push_cast; ring
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    push_cast
    nlinarith
  have hu2 : 1 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ u ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hlo.le 2
    simpa [div_pow] using hsq
  linarith [show 2 / ((m + 1 : ℕ) : ℝ) ^ 2 = 2 * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) by ring]

lemma continuous_g : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy u 0 with hlt0 | rfl | hgt0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hlt0] with t ht
    exact (g_of_nonpos ht.le).symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (min (ε / 2) (1 / 4)), by positivity, fun t ht => ?_⟩
    rw [Real.dist_eq, g_of_nonpos le_rfl, sub_zero]
    rw [Real.dist_eq, sub_zero] at ht
    by_cases ht0 : t ≤ 0
    · rw [g_of_nonpos ht0, abs_zero]; exact hε
    · have htp : 0 < t := not_le.mp ht0
      have ht1 : t ≤ 1 := by linarith [(abs_lt.mp ht).2, min_le_left (1 : ℝ) (min (ε / 2) (1 / 4))]
      have hte : t < ε / 2 := by
        have h1 : |t| < min (ε / 2) (1 / 4) := lt_of_lt_of_le ht (min_le_right _ _)
        linarith [(abs_lt.mp h1).2, min_le_left (ε / 2) (1 / 4)]
      have ht4 : t < 1 / 4 := by
        have h1 : |t| < min (ε / 2) (1 / 4) := lt_of_lt_of_le ht (min_le_right _ _)
        linarith [(abs_lt.mp h1).2, min_le_right (ε / 2) (1 / 4)]
      have hsub := g_sub_abs_le htp.le ht1
      have hgt_tri : |g t| ≤ |g t - t| + |t| := by simpa using abs_add_le (g t - t) t
      rw [abs_of_pos htp] at hgt_tri
      nlinarith
  · rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
    · let m : ℕ := Nat.floor (1 / u)
      have h1u : 1 < 1 / u := (one_lt_div hgt0).mpr hlt1
      have hm : 1 ≤ m := Nat.le_floor (by simpa using h1u.le)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hle_m : (m : ℝ) ≤ 1 / u := Nat.floor_le (by positivity)
      have hlt_m1 : 1 / u < ((m + 1 : ℕ) : ℝ) := by
        dsimp only [m]; push_cast; exact Nat.lt_floor_add_one (1 / u)
      have hlo : 1 / ((m + 1 : ℕ) : ℝ) < u := by
        rw [div_lt_iff₀ hm1_pos]
        linarith [(div_lt_iff₀ hgt0).mp hlt_m1]
      have hhi : u ≤ 1 / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]
        linarith [(le_div_iff₀ hgt0).mp hle_m]
      let a : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
      let b : ℝ := 1 / (m : ℝ)
      let fL : ℝ → ℝ := fun t => a + (b - a) * phi ((t - a) / (b - a))
      have hfL_cont : Continuous fL :=
        continuous_const.add (continuous_const.mul (continuous_phi.comp
          ((continuous_id.sub continuous_const).div_const _)))
      rcases lt_or_eq_of_le hhi with hlt_b | hub
      · refine hfL_cont.continuousAt.congr ?_
        filter_upwards [Ioo_mem_nhds hlo hlt_b] with t ht
        exact (g_eq_on_interval hm ht.1 ht.2.le).symm
      · have hm2 : 2 ≤ m := by
          by_contra hlt2
          have hm1 : m = 1 := by omega
          have : u = 1 := by rw [hub, hm1]; norm_num
          linarith
        let m' : ℕ := m - 1
        have hm' : 1 ≤ m' := by omega
        have hm'_succ : m' + 1 = m := by omega
        have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (by omega)
        let c : ℝ := 1 / (m' : ℝ)
        have hbc : b < c := by
          dsimp only [b, c]
          rw [div_lt_div_iff₀ hm_pos hm'_pos]
          have : (m' : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega)
          linarith
        let fR : ℝ → ℝ := fun t => b + (c - b) * phi ((t - b) / (c - b))
        have hfR_cont : Continuous fR :=
          continuous_const.add (continuous_const.mul (continuous_phi.comp
            ((continuous_id.sub continuous_const).div_const _)))
        have hlo_b : a < b := by dsimp only [a, b]; rw [← hub]; exact hlo
        have hfL_b : fL b = g b := by
          exact (g_eq_on_interval hm hlo_b le_rfl).symm
        have hfR_b : fR b = g b := by
          dsimp only [fR]
          rw [sub_self, zero_div, phi_zero_of_nonpos le_rfl, mul_zero, add_zero, g_inv_nat hm]
        have hleft : ContinuousWithinAt g (Iic b) b := by
          refine (hfL_cont.continuousWithinAt (s := Iic b)).congr_of_eventuallyEq ?_ hfL_b.symm
          have hmem : Ioc a b ∈ 𝓝[Iic b] b := by
            rw [mem_nhdsWithin]
            exact ⟨Ioi a, isOpen_Ioi, hlo_b, fun t ⟨ht1, ht2⟩ => ⟨ht1, ht2⟩⟩
          filter_upwards [hmem] with t ht
          exact g_eq_on_interval hm ht.1 ht.2
        have hright : ContinuousWithinAt g (Ici b) b := by
          refine (hfR_cont.continuousWithinAt (s := Ici b)).congr_of_eventuallyEq ?_ hfR_b.symm
          have hmem : Ico b c ∈ 𝓝[Ici b] b := by
            rw [mem_nhdsWithin]
            exact ⟨Iio c, isOpen_Iio, hbc, fun t ⟨ht1, ht2⟩ => ⟨ht2, ht1⟩⟩
          filter_upwards [hmem] with t ht
          rcases eq_or_lt_of_le ht.1 with rfl | hgt_b
          · exact hfR_b.symm
          · have h1 := g_eq_on_interval hm' (show 1 / ((m' + 1 : ℕ) : ℝ) < t by
              rw [hm'_succ]; exact hgt_b) ht.2.le
            simpa [fR, b, c, hm'_succ] using h1
        rw [hub]
        exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
    · let fL : ℝ → ℝ := fun t => (1 / 2 : ℝ) + (1 / 2 : ℝ) * phi ((t - 1 / 2) / (1 / 2))
      have hfL_cont : Continuous fL :=
        continuous_const.add (continuous_const.mul (continuous_phi.comp
          ((continuous_id.sub continuous_const).div_const _)))
      have hleft : ContinuousWithinAt g (Iic 1) 1 := by
        have hfL1 : fL 1 = g 1 := by
          dsimp only [fL]
          rw [g_of_one_le le_rfl]
          norm_num [phi_one_of_one_le le_rfl]
        refine (hfL_cont.continuousWithinAt (s := Iic 1)).congr_of_eventuallyEq ?_ hfL1.symm
        have hmem : Ioc (1 / 2 : ℝ) 1 ∈ 𝓝[Iic 1] 1 := by
          rw [mem_nhdsWithin]
          exact ⟨Ioi (1 / 2 : ℝ), isOpen_Ioi, by norm_num, fun t ⟨ht1, ht2⟩ => ⟨ht1, ht2⟩⟩
        filter_upwards [hmem] with t ht
        have h1 := g_eq_on_interval (m := 1) le_rfl (by norm_num; exact ht.1) (by norm_num; exact ht.2)
        dsimp only [fL]
        rw [h1]
        have h12 : (1 : ℝ) / ((1 + 1 : ℕ) : ℝ) = 1 / 2 := by norm_num
        have h11 : (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
        rw [h12, h11]
        have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        rw [hsub]
      have hright : ContinuousWithinAt g (Ici 1) 1 :=
        continuousWithinAt_const.congr (fun t ht => g_of_one_le ht) (g_of_one_le le_rfl)
      exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [Ioi_mem_nhds hgt1] with t ht
      exact (g_of_one_le ht.le).symm

def Eg : Set ℝ :=
  (⋃ m : ℕ, {1 / ((m + 1 : ℕ) : ℝ)}) ∪
  (⋃ m : ℕ, (fun t => 1 / ((m + 2 : ℕ) : ℝ) +
    (1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ)) * t) '' C9)

lemma g_locally_const_outside_Eg {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hnot : u ∉ Eg) :
    ∃ δ > 0, ∀ t, |t - u| < δ → g t = g u := by
  let m : ℕ := Nat.floor (1 / u)
  have h1u : 1 < 1 / u := (one_lt_div hu.1).mpr hu.2
  have hm : 1 ≤ m := Nat.le_floor (by simpa using h1u.le)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hle_m : (m : ℝ) ≤ 1 / u := Nat.floor_le (by positivity)
  have hlt_m1 : 1 / u < ((m + 1 : ℕ) : ℝ) := by
    dsimp only [m]; push_cast; exact Nat.lt_floor_add_one (1 / u)
  have hlo : 1 / ((m + 1 : ℕ) : ℝ) < u := by
    rw [div_lt_iff₀ hm1_pos]; linarith [(div_lt_iff₀ hu.1).mp hlt_m1]
  have hhi : u ≤ 1 / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]; linarith [(le_div_iff₀ hu.1).mp hle_m]
  have hne_b : u ≠ 1 / (m : ℝ) := by
    intro heq
    apply hnot
    left
    refine mem_iUnion.mpr ⟨m - 1, ?_⟩
    have hm_sub : m - 1 + 1 = m := by omega
    simp [hm_sub, heq]
  have hhi_lt : u < 1 / (m : ℝ) := lt_of_le_of_ne hhi hne_b
  let a : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
  let b : ℝ := 1 / (m : ℝ)
  have hL : 0 < b - a := by linarith
  let s : ℝ := (u - a) / (b - a)
  have hs_mem : s ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos (by linarith) hL
    · rw [div_lt_one hL]; linarith
  have hs_not : s ∉ C9 := by
    intro hsC
    apply hnot
    right
    refine mem_iUnion.mpr ⟨m - 1, ⟨s, hsC, ?_⟩⟩
    have h1 : m - 1 + 1 = m := by omega
    have h2 : m - 1 + 2 = m + 1 := by omega
    rw [h1, h2]
    change a + (b - a) * ((u - a) / (b - a)) = u
    field_simp [hL.ne']
    ring
  obtain ⟨δ₀, hδ₀, hphi_c⟩ := phi_locally_const_outside_C9 hs_mem hs_not
  refine ⟨min (min (u - a) (b - u)) (δ₀ * (b - a)),
    lt_min (lt_min (by linarith) (by linarith)) (mul_pos hδ₀ hL), fun t ht => ?_⟩
  have ht_lo : a < t := by
    have h1 : |t - u| < u - a := lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_left _ _))
    linarith [(abs_lt.mp h1).1]
  have ht_hi : t < b := by
    have h1 : |t - u| < b - u := lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_right _ _))
    linarith [(abs_lt.mp h1).2]
  have hts : |(t - a) / (b - a) - s| < δ₀ := by
    have h1 : |t - u| < δ₀ * (b - a) := lt_of_lt_of_le ht (min_le_right _ _)
    have heq : (t - a) / (b - a) - s = (t - u) / (b - a) := by
      dsimp only [s]; field_simp [hL.ne']; ring
    rw [heq, abs_div, abs_of_pos hL, div_lt_iff₀ hL]
    exact h1
  rw [g_eq_on_interval hm ht_lo ht_hi.le, g_eq_on_interval hm hlo hhi]
  rw [hphi_c ((t - a) / (b - a)) hts]

end HarmonicStaircase

section Cantor4

noncomputable def left4 {n : ℕ} (w : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if w i then 3 / (4 : ℝ) ^ (i.1 + 1) else 0

def I4 {n : ℕ} (w : Fin n → Bool) : Set ℝ :=
  Icc (left4 w) (left4 w + 1 / (4 : ℝ) ^ n)

def U4 (n : ℕ) : Set ℝ :=
  ⋃ w : Fin n → Bool, I4 w

def K : Set ℝ := ⋂ n : ℕ, U4 n

noncomputable def gapL {n : ℕ} (w : Fin n → Bool) : ℝ := left4 w + 1 / (4 : ℝ) ^ (n + 1)
noncomputable def gapR {n : ℕ} (w : Fin n → Bool) : ℝ := left4 w + 3 / (4 : ℝ) ^ (n + 1)
noncomputable def gapM {n : ℕ} (w : Fin n → Bool) : ℝ := left4 w + 2 / (4 : ℝ) ^ (n + 1)
def gap4 {n : ℕ} (w : Fin n → Bool) : Set ℝ := Ioo (gapL w) (gapR w)

lemma gapL_lt_gapM {n : ℕ} (w : Fin n → Bool) : gapL w < gapM w := by
  unfold gapL gapM
  have h : 1 / (4 : ℝ) ^ (n + 1) < 2 / (4 : ℝ) ^ (n + 1) :=
    div_lt_div_of_pos_right (by norm_num) (by positivity)
  linarith

lemma gapM_lt_gapR {n : ℕ} (w : Fin n → Bool) : gapM w < gapR w := by
  unfold gapM gapR
  have h : 2 / (4 : ℝ) ^ (n + 1) < 3 / (4 : ℝ) ^ (n + 1) :=
    div_lt_div_of_pos_right (by norm_num) (by positivity)
  linarith

lemma left4_snoc {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    left4 (Fin.snoc w b) = left4 w + if b then 3 / (4 : ℝ) ^ (n + 1) else 0 := by
  unfold left4
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]

lemma I4_snoc_subset {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    I4 (Fin.snoc w b) ⊆ I4 w := by
  intro x hx
  rcases hx with ⟨hlo, hhi⟩
  rw [left4_snoc] at hlo hhi
  have hpow : (1 / (4 : ℝ) ^ n) = 4 / (4 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have h14 : 1 / (4 : ℝ) ^ (n + 1) ≤ 4 / (4 : ℝ) ^ (n + 1) :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have h34 : 3 / (4 : ℝ) ^ (n + 1) + 1 / (4 : ℝ) ^ (n + 1) = 4 / (4 : ℝ) ^ (n + 1) := by ring
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hlo hhi
    exact ⟨hlo, by rw [hpow]; linarith⟩
  · simp only [↓reduceIte] at hlo hhi
    exact ⟨by linarith [show (0 : ℝ) < 3 / (4 : ℝ) ^ (n + 1) by positivity],
      by rw [hpow]; linarith⟩

lemma U4_antitone {m n : ℕ} (hmn : m ≤ n) : U4 n ⊆ U4 m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    intro x hx
    apply ih (Nat.le_add_right m k)
    obtain ⟨w, hw⟩ := mem_iUnion.mp hx
    let w' : Fin (m + k) → Bool := fun i => w i.castSucc
    have hweq : w = Fin.snoc w' (w (Fin.last (m + k))) := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp [w']
    rw [hweq] at hw
    exact mem_iUnion.mpr ⟨w', I4_snoc_subset w' _ hw⟩

lemma left4_mem_K {n : ℕ} (w : Fin n → Bool) : left4 w ∈ K := by
  refine mem_iInter.mpr fun m => ?_
  by_cases hmn : m ≤ n
  · exact U4_antitone hmn (mem_iUnion.mpr ⟨w, le_rfl, by linarith [show (0 : ℝ) < 1 / (4 : ℝ) ^ n by positivity]⟩)
  · push Not at hmn
    let u : Fin m → Bool := fun i => if h : i.1 < n then w ⟨i.1, h⟩ else false
    have hlu : left4 u = left4 w := by
      unfold left4
      have h1 : ∑ i : Fin m, (if u i then 3 / (4 : ℝ) ^ (i.1 + 1) else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < n),
            (if u i then 3 / (4 : ℝ) ^ (i.1 + 1) else 0) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [u, hi]
      rw [h1]
      refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun x : Fin n => x.1) h)
      · intro j _
        refine ⟨⟨j.1, lt_trans j.2 hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, ?_⟩
        ext; rfl
      · intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        simp [u, hlt]
    refine mem_iUnion.mpr ⟨u, ?_, ?_⟩
    · rw [hlu]
    · rw [hlu]; linarith [show (0 : ℝ) < 1 / (4 : ℝ) ^ m by positivity]

lemma I4_sep_lt {n : ℕ} {w₁ w₂ : Fin n → Bool} {j : ℕ} (hj : j < n)
    (hprev : ∀ i : Fin n, i.1 < j → w₁ i = w₂ i)
    (hbf1 : w₁ ⟨j, hj⟩ = false) (hbf2 : w₂ ⟨j, hj⟩ = true)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ I4 w₁) (hx₂ : x₂ ∈ I4 w₂) :
    2 / (4 : ℝ) ^ n ≤ x₂ - x₁ := by
  have hle_x1 : x₁ ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < j),
      if w₁ i then 3 / (4 : ℝ) ^ (i.1 + 1) else 0) + 1 / (4 : ℝ) ^ (j + 1) := by
    have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i.1),
        (if w₁ i then 3 / (4 : ℝ) ^ (i.1 + 1) else 0) + 1 / (4 : ℝ) ^ n ≤
        1 / (4 : ℝ) ^ (j + 1) := by
      have hle_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i.1),
          (if w₁ i then 3 / (4 : ℝ) ^ (i.1 + 1) else 0) ≤
          ∑ k ∈ Finset.Ico (j + 1) n, 3 / (4 : ℝ) ^ (k + 1) := by
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i.1),
            (if w₁ i then 3 / (4 : ℝ) ^ (i.1 + 1) else 0) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i.1), 3 / (4 : ℝ) ^ (i.1 + 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          cases w₁ i <;> simp <;> positivity
        refine h1.trans (le_of_eq ?_)
        refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Ico]; exact ⟨(Finset.mem_filter.mp hi).2, i.2⟩
        · intro i₁ _ i₂ _ h; ext; exact h
        · intro k hk
          rw [Finset.mem_Ico] at hk
          exact ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, rfl⟩
        · intro _ _; rfl
      have htelesc : ∀ d : ℕ, ∑ k ∈ Finset.Ico (j + 1) (j + 1 + d), 3 / (4 : ℝ) ^ (k + 1) +
          1 / (4 : ℝ) ^ (j + 1 + d) = 1 / (4 : ℝ) ^ (j + 1) := by
        intro d
        induction d with
        | zero => simp
        | succ d ihd =>
          rw [show j + 1 + (d + 1) = (j + 1 + d) + 1 by omega,
            Finset.sum_Ico_succ_top (by omega)]
          have hstep : 3 / (4 : ℝ) ^ (j + 1 + d + 1) + 1 / (4 : ℝ) ^ (j + 1 + d + 1) =
              1 / (4 : ℝ) ^ (j + 1 + d) := by rw [pow_succ]; ring
          linarith
      have htel := htelesc (n - (j + 1))
      rw [show j + 1 + (n - (j + 1)) = n by omega] at htel
      linarith
    have hsplit : left4 w₁ =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < j),
          if w₁ i then 3 / (4 : ℝ) ^ (i.1 + 1) else 0) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i.1),
          if w₁ i then 3 / (4 : ℝ) ^ (i.1 + 1) else 0) := by
      unfold left4
      have hpart : (Finset.univ : Finset (Fin n)) =
          Finset.univ.filter (fun i : Fin n => i.1 < j) ∪
          ({⟨j, hj⟩} ∪ Finset.univ.filter (fun i : Fin n => j < i.1)) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
          true_and, true_iff]
        rcases lt_trichotomy i.1 j with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr h)
      have hdisj1 : Disjoint ({⟨j, hj⟩} : Finset (Fin n)) (Finset.univ.filter fun i : Fin n => j < i.1) := by
        rw [Finset.disjoint_singleton_left, Finset.mem_filter]; dsimp; omega
      have hdisj2 : Disjoint (Finset.univ.filter fun i : Fin n => i.1 < j)
          ({⟨j, hj⟩} ∪ Finset.univ.filter fun i : Fin n => j < i.1) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton] at hi1 hi2
        rcases hi2 with rfl | hi2
        · dsimp at hi1; omega
        · omega
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      simp [hbf1]
    linarith [hx₁.2]
  have hge_x2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < j),
      if w₁ i then 3 / (4 : ℝ) ^ (i.1 + 1) else 0) + 3 / (4 : ℝ) ^ (j + 1) ≤ x₂ := by
    have hsub : (Finset.univ.filter (fun i : Fin n => i.1 < j) ∪ {⟨j, hj⟩}) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < j) ∪ {⟨j, hj⟩},
        (if w₂ i then 3 / (4 : ℝ) ^ (i.1 + 1) else 0) ≤ left4 w₂ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => ?_
      cases w₂ i <;> simp <;> positivity
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => i.1 < j) ({⟨j, hj⟩} : Finset (Fin n)) := by
      rw [Finset.disjoint_singleton_right, Finset.mem_filter]; dsimp; omega
    rw [Finset.sum_union hdisj, Finset.sum_singleton] at hsum_le
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < j),
        (if w₂ i then 3 / (4 : ℝ) ^ (i.1 + 1) else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < j),
        (if w₁ i then 3 / (4 : ℝ) ^ (i.1 + 1) else 0) :=
      Finset.sum_congr rfl fun i hi => by rw [← hprev i (Finset.mem_filter.mp hi).2]
    rw [hcongr, hbf2] at hsum_le
    simp only [↓reduceIte] at hsum_le
    linarith [hx₂.1]
  have hpow_le : 2 / (4 : ℝ) ^ n ≤ 2 / (4 : ℝ) ^ (j + 1) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [show 3 / (4 : ℝ) ^ (j + 1) - 1 / (4 : ℝ) ^ (j + 1) = 2 / (4 : ℝ) ^ (j + 1) by ring]

lemma I4_sep {n : ℕ} {w₁ w₂ : Fin n → Bool} (hne : w₁ ≠ w₂)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ I4 w₁) (hx₂ : x₂ ∈ I4 w₂) :
    2 / (4 : ℝ) ^ n ≤ |x₁ - x₂| := by
  have hex : ∃ j : ℕ, ∃ hj : j < n, w₁ ⟨j, hj⟩ ≠ w₂ ⟨j, hj⟩ := by
    by_contra hall
    push Not at hall
    apply hne
    ext i
    exact hall i.1 i.2
  let j := Nat.find hex
  obtain ⟨hj, hdiff⟩ := Nat.find_spec hex
  have hprev : ∀ i : Fin n, i.1 < j → w₁ i = w₂ i := by
    intro i hi
    by_contra hne_i
    exact Nat.find_min hex hi ⟨i.2, hne_i⟩
  cases h1 : w₁ ⟨j, hj⟩ <;> cases h2 : w₂ ⟨j, hj⟩
  · exact absurd (h1.trans h2.symm) hdiff
  · have h := I4_sep_lt hj hprev h1 h2 hx₁ hx₂
    rw [abs_sub_comm]
    exact h.trans (le_abs_self _)
  · have h := I4_sep_lt hj (fun i hi => (hprev i hi).symm) h2 h1 hx₂ hx₁
    exact h.trans (le_abs_self _)
  · exact absurd (h1.trans h2.symm) hdiff

lemma I4_disjoint {n : ℕ} {w₁ w₂ : Fin n → Bool} (hne : w₁ ≠ w₂) :
    Disjoint (I4 w₁) (I4 w₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hsep := I4_sep hne hx₁ hx₂
  rw [sub_self, abs_zero] at hsep
  linarith [show (0 : ℝ) < 2 / (4 : ℝ) ^ n by positivity]

lemma gap4_subset_I4 {n : ℕ} (w : Fin n → Bool) : gap4 w ⊆ I4 w := by
  intro x hx
  rcases hx with ⟨hlo, hhi⟩
  unfold gapL at hlo
  unfold gapR at hhi
  have hpow : 1 / (4 : ℝ) ^ n = 4 / (4 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have h34 : 3 / (4 : ℝ) ^ (n + 1) + 1 / (4 : ℝ) ^ (n + 1) = 4 / (4 : ℝ) ^ (n + 1) := by ring
  refine ⟨?_, ?_⟩
  · linarith [show (0 : ℝ) < 1 / (4 : ℝ) ^ (n + 1) by positivity]
  · rw [hpow]; linarith [show (0 : ℝ) < 1 / (4 : ℝ) ^ (n + 1) by positivity]

lemma gap4_disjoint_U4_succ {n : ℕ} (w : Fin n → Bool) :
    Disjoint (gap4 w) (U4 (n + 1)) := by
  rw [Set.disjoint_left]
  intro x hxg hxu
  obtain ⟨u, hu⟩ := mem_iUnion.mp hxu
  let u₀ : Fin n → Bool := fun i => u i.castSucc
  have hueq : u = Fin.snoc u₀ (u (Fin.last n)) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [u₀]
  rw [hueq] at hu
  by_cases heq : u₀ = w
  · subst heq
    rcases hxg with ⟨hgl, hgr⟩
    unfold gapL at hgl
    unfold gapR at hgr
    rcases hu with ⟨hlo, hhi⟩
    rw [left4_snoc] at hlo hhi
    cases hb : u (Fin.last n)
    · rw [hb] at hhi
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hhi
      linarith
    · rw [hb] at hlo
      simp only [↓reduceIte] at hlo
      linarith
  · exact Set.disjoint_left.mp (I4_disjoint heq) (I4_snoc_subset u₀ _ hu) (gap4_subset_I4 w hxg)

lemma gap4_disjoint_K {n : ℕ} (w : Fin n → Bool) : Disjoint (gap4 w) K :=
  (gap4_disjoint_U4_succ w).mono_right (iInter_subset U4 (n + 1))

lemma gap4_pairwise_disjoint :
    Pairwise (fun p₁ p₂ : Σ n : ℕ, Fin n → Bool => Disjoint (gap4 p₁.2) (gap4 p₂.2)) := by
  intro ⟨n₁, w₁⟩ ⟨n₂, w₂⟩ hne
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · have hsub : gap4 w₂ ⊆ U4 (n₁ + 1) :=
      (gap4_subset_I4 w₂).trans ((subset_iUnion I4 w₂).trans (U4_antitone hlt))
    exact (gap4_disjoint_U4_succ w₁).mono_right hsub
  · have hwne : w₁ ≠ w₂ := fun h => hne (by subst h; rfl)
    exact (I4_disjoint hwne).mono (gap4_subset_I4 w₁) (gap4_subset_I4 w₂)
  · have hsub : gap4 w₁ ⊆ U4 (n₂ + 1) :=
      (gap4_subset_I4 w₁).trans ((subset_iUnion I4 w₁).trans (U4_antitone hgt))
    exact ((gap4_disjoint_U4_succ w₂).mono_right hsub).symm

lemma Icc_diff_K_eq_iUnion_gap4 :
    Icc (0 : ℝ) 1 \ K = ⋃ p : Σ n : ℕ, Fin n → Bool, gap4 p.2 := by
  classical
  ext y
  constructor
  · rintro ⟨hy01, hyK⟩
    simp only [K, mem_iInter, not_forall] at hyK
    have hex : ∃ m : ℕ, y ∉ U4 m := hyK
    let m := Nat.find hex
    have hm_not : y ∉ U4 m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hm_not
      apply hm_not
      refine mem_iUnion.mpr ⟨Fin.elim0, ?_⟩
      simpa [I4, left4] using hy01
    let n := m - 1
    have hmn : m = n + 1 := by omega
    have hy_in : y ∈ U4 n := by
      by_contra hnot
      exact Nat.find_min hex (show n < m by omega) hnot
    obtain ⟨w, hw⟩ := mem_iUnion.mp hy_in
    rw [hmn] at hm_not
    have hnotL : ¬ (y ≤ gapL w) := by
      intro hle
      apply hm_not
      refine mem_iUnion.mpr ⟨Fin.snoc w false, ?_, ?_⟩
      · rw [left4_snoc]; simp [hw.1]
      · rw [left4_snoc]; simpa [gapL] using hle
    have hnotR : ¬ (gapR w ≤ y) := by
      intro hge
      apply hm_not
      refine mem_iUnion.mpr ⟨Fin.snoc w true, ?_, ?_⟩
      · rw [left4_snoc]; simpa [gapR] using hge
      · rw [left4_snoc]
        have hpow : 1 / (4 : ℝ) ^ n = 4 / (4 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
        have h34 : 3 / (4 : ℝ) ^ (n + 1) + 1 / (4 : ℝ) ^ (n + 1) = 4 / (4 : ℝ) ^ (n + 1) := by ring
        simp only [↓reduceIte]
        linarith [hw.2]
    exact mem_iUnion.mpr ⟨⟨n, w⟩, not_le.mp hnotL, not_le.mp hnotR⟩
  · intro hy
    obtain ⟨⟨n, w⟩, hgap⟩ := mem_iUnion.mp hy
    have hU0 : gap4 w ⊆ U4 0 := (gap4_subset_I4 w).trans ((subset_iUnion I4 w).trans (U4_antitone (Nat.zero_le n)))
    have hy01 : y ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨w0, hw0⟩ := mem_iUnion.mp (hU0 hgap)
      simpa [I4, left4] using hw0
    exact ⟨hy01, Set.disjoint_left.mp (gap4_disjoint_K w) hgap⟩

lemma isCompact_K : IsCompact K := by
  have hsub : K ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨w0, hw0⟩ := mem_iUnion.mp (mem_iInter.mp hx 0)
    simpa [I4, left4] using hw0
  have hclosed : IsClosed K := by
    refine isClosed_iInter fun n => ?_
    exact isClosed_iUnion_of_finite fun _ => isClosed_Icc
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

end Cantor4

section RealCounterexample

open scoped Classical in
noncomputable def fReal (y : ℝ) : ℝ :=
  if h : ∃ p : Σ n : ℕ, Fin n → Bool, y ∈ gap4 p.2 then
    let w := h.choose.2
    if y ≤ gapM w then gapL w + g (y - gapL w)
    else gapR w - g (gapR w - y)
  else y

lemma fReal_eq_on_gap {n : ℕ} (w : Fin n → Bool) {y : ℝ} (hy : y ∈ gap4 w) :
    fReal y = if y ≤ gapM w then gapL w + g (y - gapL w) else gapR w - g (gapR w - y) := by
  classical
  unfold fReal
  have hex : ∃ p : Σ n : ℕ, Fin n → Bool, y ∈ gap4 p.2 := ⟨⟨n, w⟩, hy⟩
  rw [dif_pos hex]
  have hpeq : hex.choose = ⟨n, w⟩ := by
    by_contra hne
    exact Set.disjoint_left.mp (gap4_pairwise_disjoint hne) hex.choose_spec hy
  rw [hpeq]

lemma fReal_eq_self_of_mem_K {x : ℝ} (hx : x ∈ K) : fReal x = x := by
  classical
  unfold fReal
  rw [dif_neg]
  rintro ⟨⟨n, w⟩, hgap⟩
  exact Set.disjoint_left.mp (gap4_disjoint_K w) hgap hx

lemma fReal_sub_self_le {x : ℝ} (hx : x ∈ K) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    |fReal y - y| ≤ 2 * (y - x) ^ 2 := by
  by_cases hyK : y ∈ K
  · rw [fReal_eq_self_of_mem_K hyK, sub_self, abs_zero]
    positivity
  · have hy_diff : y ∈ Icc (0 : ℝ) 1 \ K := ⟨⟨hy.1.le, hy.2.le⟩, hyK⟩
    rw [Icc_diff_K_eq_iUnion_gap4] at hy_diff
    obtain ⟨⟨n, w⟩, hgap⟩ := mem_iUnion.mp hy_diff
    rw [fReal_eq_on_gap w hgap]
    have hx_out : x ≤ gapL w ∨ gapR w ≤ x := by
      by_contra hnot
      push Not at hnot
      exact Set.disjoint_left.mp (gap4_disjoint_K w) hnot hx
    have hhalf : gapM w - gapL w = 1 / (4 : ℝ) ^ (n + 1) := by unfold gapM gapL; ring
    have hhalfR : gapR w - gapM w = 1 / (4 : ℝ) ^ (n + 1) := by unfold gapR gapM; ring
    have hhalf_le1 : 1 / (4 : ℝ) ^ (n + 1) ≤ 1 := by
      have : (1 : ℝ) ≤ (4 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
      exact div_le_one_of_le₀ this (by positivity)
    split_ifs with hle
    · have hu0 : 0 ≤ y - gapL w := by linarith [hgap.1]
      have hu1 : y - gapL w ≤ 1 := by linarith
      have hg := g_sub_abs_le hu0 hu1
      have hrew : gapL w + g (y - gapL w) - y = g (y - gapL w) - (y - gapL w) := by ring
      rw [hrew]
      have hdist : y - gapL w ≤ |y - x| := by
        rcases hx_out with hxl | hxr
        · exact (by linarith : y - gapL w ≤ y - x).trans (le_abs_self _)
        · have : y - gapL w ≤ gapR w - y := by linarith
          exact (by linarith : y - gapL w ≤ x - y).trans (by rw [abs_sub_comm]; exact le_abs_self _)
      have hsq : (y - gapL w) ^ 2 ≤ (y - x) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ hu0 hdist 2
      linarith
    · push Not at hle
      have hu0 : 0 ≤ gapR w - y := by linarith [hgap.2]
      have hu1 : gapR w - y ≤ 1 := by linarith
      have hg := g_sub_abs_le hu0 hu1
      have hrew : gapR w - g (gapR w - y) - y = -(g (gapR w - y) - (gapR w - y)) := by ring
      rw [hrew, abs_neg]
      have hdist : gapR w - y ≤ |y - x| := by
        rcases hx_out with hxl | hxr
        · have : gapR w - y ≤ y - gapL w := by linarith
          exact (by linarith : gapR w - y ≤ y - x).trans (le_abs_self _)
        · exact (by linarith : gapR w - y ≤ x - y).trans (by rw [abs_sub_comm]; exact le_abs_self _)
      have hsq : (gapR w - y) ^ 2 ≤ (y - x) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ hu0 hdist 2
      linarith

lemma hasDerivAt_fReal_of_mem_K {x : ℝ} (hx : x ∈ K) (hx01 : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt fReal 1 x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmem : Ioo (-x) (1 - x) \ {0} ∈ 𝓝[≠] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    exact ⟨Ioo (-x) (1 - x), isOpen_Ioo, ⟨by linarith [hx01.1], by linarith [hx01.2]⟩, Subset.rfl⟩
  have hball : Metric.ball (0 : ℝ) (ε / 2) \ {0} ∈ 𝓝[≠] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    exact ⟨Metric.ball 0 (ε / 2), isOpen_ball, mem_ball_self (by positivity), Subset.rfl⟩
  filter_upwards [Filter.inter_mem hmem hball] with t ⟨⟨ht1, ht0⟩, ⟨ht2, _⟩⟩
  rw [Real.dist_eq, smul_eq_mul, fReal_eq_self_of_mem_K hx]
  have hne : t ≠ 0 := by simpa using ht0
  have hxt : x + t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht1.1], by linarith [ht1.2]⟩
  have hsub := fReal_sub_self_le hx hxt
  rw [show x + t - x = t by ring] at hsub
  have hrew : t⁻¹ * (fReal (x + t) - x) - 1 = (fReal (x + t) - (x + t)) / t := by
    field_simp [hne]; ring
  rw [hrew, abs_div]
  have ht_pos : 0 < |t| := abs_pos.mpr hne
  have ht_lt : |t| < ε / 2 := by simpa [Real.dist_eq] using ht2
  rw [div_lt_iff₀ ht_pos]
  calc |fReal (x + t) - (x + t)| ≤ 2 * t ^ 2 := hsub
    _ = 2 * |t| * |t| := by rw [← sq_abs]; ring
    _ < ε * |t| := by nlinarith

lemma continuousAt_fReal_on_gap {n : ℕ} (w : Fin n → Bool) {y : ℝ} (hy : y ∈ gap4 w) :
    ContinuousAt fReal y := by
  let fL : ℝ → ℝ := fun t => gapL w + g (t - gapL w)
  let fR : ℝ → ℝ := fun t => gapR w - g (gapR w - t)
  have hfL_c : Continuous fL := continuous_const.add (continuous_g.comp (continuous_id.sub continuous_const))
  have hfR_c : Continuous fR := continuous_const.sub (continuous_g.comp (continuous_const.sub continuous_id))
  have hmatch : fL (gapM w) = fR (gapM w) := by
    dsimp only [fL, fR]
    have h1 : gapM w - gapL w = 1 / ((4 ^ (n + 1) : ℕ) : ℝ) := by
      unfold gapM gapL; push_cast; ring
    have h2 : gapR w - gapM w = 1 / ((4 ^ (n + 1) : ℕ) : ℝ) := by
      unfold gapR gapM; push_cast; ring
    have h4 : 1 ≤ 4 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
    rw [h1, h2, g_inv_nat h4]
    unfold gapL gapR; push_cast; ring
  have hf_match : fReal (gapM w) = fL (gapM w) := by
    have hM_mem : gapM w ∈ gap4 w := ⟨gapL_lt_gapM w, gapM_lt_gapR w⟩
    rw [fReal_eq_on_gap w hM_mem, if_pos le_rfl]
  rcases lt_trichotomy y (gapM w) with hlt | rfl | hgt
  · refine hfL_c.continuousAt.congr ?_
    filter_upwards [Ioo_mem_nhds hy.1 hlt] with t ht
    rw [fReal_eq_on_gap w ⟨ht.1, lt_trans ht.2 (gapM_lt_gapR w)⟩,
      if_pos ht.2.le]
  · have hleft : ContinuousWithinAt fReal (Iic (gapM w)) (gapM w) := by
      refine (hfL_c.continuousWithinAt (s := Iic (gapM w))).congr_of_eventuallyEq ?_ hf_match
      have hmem : Ioc (gapL w) (gapM w) ∈ 𝓝[Iic (gapM w)] (gapM w) := by
        rw [mem_nhdsWithin]
        exact ⟨Ioi (gapL w), isOpen_Ioi, hy.1, fun t ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
      filter_upwards [hmem] with t ht
      rw [fReal_eq_on_gap w ⟨ht.1, lt_of_le_of_lt ht.2 hy.2⟩, if_pos ht.2]
    have hright : ContinuousWithinAt fReal (Ici (gapM w)) (gapM w) := by
      refine (hfR_c.continuousWithinAt (s := Ici (gapM w))).congr_of_eventuallyEq ?_ (hf_match.trans hmatch)
      have hmem : Ico (gapM w) (gapR w) ∈ 𝓝[Ici (gapM w)] (gapM w) := by
        rw [mem_nhdsWithin]
        exact ⟨Iio (gapR w), isOpen_Iio, hy.2, fun t ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
      filter_upwards [hmem] with t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hgt'
      · exact hf_match.trans hmatch
      · rw [fReal_eq_on_gap w ⟨lt_trans hy.1 hgt', ht.2⟩, if_neg (not_le.mpr hgt')]
    exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
  · refine hfR_c.continuousAt.congr ?_
    filter_upwards [Ioo_mem_nhds hgt hy.2] with t ht
    rw [fReal_eq_on_gap w ⟨lt_trans (gapL_lt_gapM w) ht.1, ht.2⟩,
      if_neg (not_le.mpr ht.1)]

lemma continuousOn_fReal : ContinuousOn fReal (Ioo (0 : ℝ) 1) := by
  intro y hy
  by_cases hyK : y ∈ K
  · exact (hasDerivAt_fReal_of_mem_K hyK hy).continuousAt.continuousWithinAt
  · have hy_diff : y ∈ Icc (0 : ℝ) 1 \ K := ⟨⟨hy.1.le, hy.2.le⟩, hyK⟩
    rw [Icc_diff_K_eq_iUnion_gap4] at hy_diff
    obtain ⟨⟨n, w⟩, hgap⟩ := mem_iUnion.mp hy_diff
    exact (continuousAt_fReal_on_gap w hgap).continuousWithinAt

def badSet : Set ℝ :=
  ⋃ p : Σ n : ℕ, Fin n → Bool,
    ({gapM p.2} ∪ ((fun u => gapL p.2 + u) '' Eg) ∪ ((fun u => gapR p.2 - u) '' Eg))

lemma hasDerivAt_fReal_zero_outside {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hyK : y ∉ K) (hyB : y ∉ badSet) :
    HasDerivAt fReal 0 y := by
  have hy_diff : y ∈ Icc (0 : ℝ) 1 \ K := ⟨⟨hy.1.le, hy.2.le⟩, hyK⟩
  rw [Icc_diff_K_eq_iUnion_gap4] at hy_diff
  obtain ⟨⟨n, w⟩, hgap⟩ := mem_iUnion.mp hy_diff
  have hnotp : y ∉ ({gapM w} ∪ ((fun u => gapL w + u) '' Eg) ∪ ((fun u => gapR w - u) '' Eg)) :=
    fun h => hyB (mem_iUnion.mpr ⟨⟨n, w⟩, h⟩)
  have hneM : y ≠ gapM w := fun h => hnotp (Or.inl (Or.inl h))
  have hnotL : y - gapL w ∉ Eg := fun h =>
    hnotp (Or.inl (Or.inr ⟨y - gapL w, h, by ring⟩))
  have hnotR : gapR w - y ∉ Eg := fun h =>
    hnotp (Or.inr ⟨gapR w - y, h, by ring⟩)
  have hhalf_lt1 : 1 / (4 : ℝ) ^ (n + 1) < 1 := by
    have : (1 : ℝ) < (4 : ℝ) ^ (n + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)
    exact (div_lt_one (by positivity)).mpr this
  rcases lt_or_gt_of_ne hneM with hlt | hgt
  · have hu : y - gapL w ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨by linarith [hgap.1], ?_⟩
      have : gapM w - gapL w = 1 / (4 : ℝ) ^ (n + 1) := by unfold gapM gapL; ring
      linarith
    obtain ⟨δ, hδ, hgc⟩ := g_locally_const_outside_Eg hu hnotL
    have hev : fReal =ᶠ[𝓝 y] fun _ => fReal y := by
      have hmem := Filter.inter_mem (Ioo_mem_nhds hgap.1 hlt) (Metric.ball_mem_nhds y hδ)
      filter_upwards [hmem] with t ⟨ht, htb⟩
      have ht_gap : t ∈ gap4 w := ⟨ht.1, lt_trans ht.2 (gapM_lt_gapR w)⟩
      rw [fReal_eq_on_gap w ht_gap, if_pos ht.2.le, fReal_eq_on_gap w hgap, if_pos hlt.le]
      have hdist : |(t - gapL w) - (y - gapL w)| < δ := by
        simpa [Real.dist_eq, sub_sub_sub_cancel_right] using htb
      rw [hgc (t - gapL w) hdist]
    exact (hasDerivAt_const y (fReal y)).congr_of_eventuallyEq hev
  · have hu : gapR w - y ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨by linarith [hgap.2], ?_⟩
      have : gapR w - gapM w = 1 / (4 : ℝ) ^ (n + 1) := by unfold gapR gapM; ring
      linarith
    obtain ⟨δ, hδ, hgc⟩ := g_locally_const_outside_Eg hu hnotR
    have hev : fReal =ᶠ[𝓝 y] fun _ => fReal y := by
      have hmem := Filter.inter_mem (Ioo_mem_nhds hgt hgap.2) (Metric.ball_mem_nhds y hδ)
      filter_upwards [hmem] with t ⟨ht, htb⟩
      have ht_gap : t ∈ gap4 w := ⟨lt_trans (gapL_lt_gapM w) ht.1, ht.2⟩
      rw [fReal_eq_on_gap w ht_gap, if_neg (not_le.mpr ht.1), fReal_eq_on_gap w hgap, if_neg (not_le.mpr hgt)]
      have hdist : |(gapR w - t) - (gapR w - y)| < δ := by
        rw [show (gapR w - t) - (gapR w - y) = -(t - y) by ring, abs_neg]
        simpa [Real.dist_eq] using htb
      rw [hgc (gapR w - t) hdist]
    exact (hasDerivAt_const y (fReal y)).congr_of_eventuallyEq hev

end RealCounterexample

section HausdorffEstimates

lemma hausdorffMeasure_eq_zero_of_covers (d : ℝ) (_hd : 0 < d) (S : Set ℝ)
    (hcov : ∀ r : ℝ, 0 < r →
      ∃ (N : ℕ) (t : Fin N → Set ℝ),
        S ⊆ ⋃ i, t i ∧
        (∀ i, Metric.ediam (t i) ≤ ENNReal.ofReal r) ∧
        (∑ i : Fin N, Metric.ediam (t i) ^ d ≤ ENNReal.ofReal r)) :
    Measure.hausdorffMeasure d S = 0 := by
  by_contra hne
  have hpos : 0 < Measure.hausdorffMeasure d S := pos_iff_ne_zero.mpr hne
  have hle_eps : ∀ ε : ℝ, 0 < ε → Measure.hausdorffMeasure d S ≤ ENNReal.ofReal ε := by
    intro ε hε
    rw [Measure.hausdorffMeasure_apply]
    refine iSup₂_le fun δ hδ => ?_
    obtain ⟨r, hr_pos, hr_δ, hr_ε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ δ ∧ r ≤ ε := by
      by_cases htop : δ = ⊤
      · exact ⟨ε, hε, by simp [htop], le_rfl⟩
      · have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
        refine ⟨min ε (δ.toReal / 2), lt_min hε (by linarith), ?_, min_le_left _ _⟩
        calc ENNReal.ofReal (min ε (δ.toReal / 2))
            ≤ ENNReal.ofReal δ.toReal := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε (δ.toReal / 2)])
          _ = δ := ENNReal.ofReal_toReal htop
    obtain ⟨N, t, hsub, hdiam, hsum⟩ := hcov r hr_pos
    let t' : ℕ → Set ℝ := fun k => if h : k < N then t ⟨k, h⟩ else ∅
    have hsub' : S ⊆ ⋃ k : ℕ, t' k := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub hx)
      refine mem_iUnion.mpr ⟨i.1, ?_⟩
      simpa [t', i.2] using hi
    have hdiam' : ∀ k : ℕ, Metric.ediam (t' k) ≤ δ := by
      intro k
      dsimp only [t']
      split_ifs with hk
      · exact (hdiam ⟨k, hk⟩).trans hr_δ
      · simp
    refine (iInf₂_le t' hsub').trans ((iInf_le _ hdiam').trans ?_)
    have htsum : (∑' k : ℕ, ⨆ (_ : (t' k).Nonempty), Metric.ediam (t' k) ^ d) ≤
        ∑ i : Fin N, Metric.ediam (t i) ^ d := by
      have hterm : ∀ k : ℕ, (⨆ (_ : (t' k).Nonempty), Metric.ediam (t' k) ^ d) ≤
          if h : k < N then Metric.ediam (t ⟨k, h⟩) ^ d else 0 := by
        intro k
        dsimp only [t']
        split_ifs with hk
        · exact iSup_le fun _ => le_rfl
        · simp
      calc (∑' k : ℕ, ⨆ (_ : (t' k).Nonempty), Metric.ediam (t' k) ^ d)
          ≤ ∑' k : ℕ, (if h : k < N then Metric.ediam (t ⟨k, h⟩) ^ d else 0) :=
            ENNReal.tsum_le_tsum hterm
        _ = ∑ k ∈ Finset.range N, (if h : k < N then Metric.ediam (t ⟨k, h⟩) ^ d else 0) := by
            refine tsum_eq_sum fun k hk => ?_
            rw [Finset.mem_range, not_lt] at hk
            simp [not_lt.mpr hk]
        _ = ∑ i : Fin N, Metric.ediam (t i) ^ d := by
            refine Finset.sum_bij (fun k hk => ⟨k, Finset.mem_range.mp hk⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro k₁ _ k₂ _ h; exact congrArg Fin.val h
            · intro i _; exact ⟨i.1, Finset.mem_range.mpr i.2, by ext; rfl⟩
            · intro k hk; simp [Finset.mem_range.mp hk]
    exact htsum.trans (hsum.trans (ENNReal.ofReal_le_ofReal hr_ε))
  have hzero : Measure.hausdorffMeasure d S ≤ 0 := by
    by_contra hgt
    push Not at hgt
    by_cases htop : Measure.hausdorffMeasure d S = ⊤
    · have h1 := hle_eps 1 one_pos
      rw [htop] at h1
      exact ENNReal.top_ne_ofReal (le_antisymm h1 le_top)
    · have hr : 0 < (Measure.hausdorffMeasure d S).toReal := ENNReal.toReal_pos hne htop
      have h1 := hle_eps ((Measure.hausdorffMeasure d S).toReal / 2) (by linarith)
      have h2 : ENNReal.ofReal ((Measure.hausdorffMeasure d S).toReal / 2) <
          Measure.hausdorffMeasure d S := by
        conv_rhs => rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith)
      exact not_lt_of_ge h1 h2
  exact hne (le_antisymm hzero bot_le)

lemma ediam_Icc_le (a L : ℝ) (_hL : 0 ≤ L) :
    Metric.ediam (Icc a (a + L)) ≤ ENNReal.ofReal L := by
  rw [Metric.ediam_le_iff]
  intro x hx y hy
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩)

lemma hausdorffMeasure_C9_zero (d : ℝ) (hd : 1 / 2 ≤ d) :
    Measure.hausdorffMeasure d C9 = 0 := by
  refine hausdorffMeasure_eq_zero_of_covers d (by linarith) C9 fun r hr => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (2 / 3 : ℝ) < 1)
  have h19 : (1 / 9 : ℝ) ^ n ≤ r := by
    have hle : (1 / 9 : ℝ) ^ n ≤ (2 / 3 : ℝ) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    exact hle.trans hn.le
  let e := (Fintype.equivFin (Fin n → Bool)).symm
  refine ⟨Fintype.card (Fin n → Bool), fun i => I9 (e i), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw⟩ := mem_iUnion.mp (mem_iInter.mp hx n)
    exact mem_iUnion.mpr ⟨e.symm w, by simpa [e] using hw⟩
  · intro i
    have h1 : Metric.ediam (I9 (e i)) ≤ ENNReal.ofReal (1 / (9 : ℝ) ^ n) :=
      ediam_Icc_le (left9 (e i)) (1 / (9 : ℝ) ^ n) (by positivity)
    rw [← one_div_pow] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal h19)
  · have hterm : ∀ i : Fin (Fintype.card (Fin n → Bool)),
        Metric.ediam (I9 (e i)) ^ d ≤ ENNReal.ofReal ((1 / 3 : ℝ) ^ n) := by
      intro i
      have h1 : Metric.ediam (I9 (e i)) ≤ ENNReal.ofReal (1 / (9 : ℝ) ^ n) :=
        ediam_Icc_le (left9 (e i)) (1 / (9 : ℝ) ^ n) (by positivity)
      rw [← one_div_pow] at h1
      have h2 : Metric.ediam (I9 (e i)) ^ d ≤ ENNReal.ofReal ((1 / 9 : ℝ) ^ n) ^ d :=
        ENNReal.rpow_le_rpow h1 (by linarith)
      have h3 : ENNReal.ofReal ((1 / 9 : ℝ) ^ n) ^ d ≤ ENNReal.ofReal ((1 / 3 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle_r : ((1 / 9 : ℝ) ^ n) ^ d ≤ ((1 / 9 : ℝ) ^ n) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hd
        have heq_r : ((1 / 9 : ℝ) ^ n) ^ (1 / 2 : ℝ) = (1 / 3 : ℝ) ^ n := by
          have h9 : (1 / 9 : ℝ) ^ n = ((1 / 3 : ℝ) ^ n) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h9, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        linarith
      exact h2.trans h3
    calc ∑ i : Fin (Fintype.card (Fin n → Bool)), Metric.ediam (I9 (e i)) ^ d
        ≤ ∑ _i : Fin (Fintype.card (Fin n → Bool)), ENNReal.ofReal ((1 / 3 : ℝ) ^ n) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (Fintype.card (Fin n → Bool) : ℝ≥0∞) * ENNReal.ofReal ((1 / 3 : ℝ) ^ n) := by
          simp
      _ = ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := by
          have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
          rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast
          rw [← mul_pow]; norm_num
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hn.le

lemma hausdorffMeasure_K_one_zero : Measure.hausdorffMeasure (1 : ℝ) K = 0 := by
  refine hausdorffMeasure_eq_zero_of_covers 1 one_pos K fun r hr => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  have h14 : (1 / 4 : ℝ) ^ n ≤ r :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num) n).trans hn.le
  let e := (Fintype.equivFin (Fin n → Bool)).symm
  refine ⟨Fintype.card (Fin n → Bool), fun i => I4 (e i), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw⟩ := mem_iUnion.mp (mem_iInter.mp hx n)
    exact mem_iUnion.mpr ⟨e.symm w, by simpa [e] using hw⟩
  · intro i
    have h1 : Metric.ediam (I4 (e i)) ≤ ENNReal.ofReal (1 / (4 : ℝ) ^ n) :=
      ediam_Icc_le (left4 (e i)) (1 / (4 : ℝ) ^ n) (by positivity)
    rw [← one_div_pow] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal h14)
  · calc ∑ i : Fin (Fintype.card (Fin n → Bool)), Metric.ediam (I4 (e i)) ^ (1 : ℝ)
        ≤ ∑ _i : Fin (Fintype.card (Fin n → Bool)), ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [ENNReal.rpow_one]
          have h1 : Metric.ediam (I4 (e i)) ≤ ENNReal.ofReal (1 / (4 : ℝ) ^ n) :=
            ediam_Icc_le (left4 (e i)) (1 / (4 : ℝ) ^ n) (by positivity)
          rwa [← one_div_pow] at h1
      _ = (Fintype.card (Fin n → Bool) : ℝ≥0∞) * ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by simp
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
          have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
          rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast
          rw [← mul_pow]; norm_num
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hn.le

lemma hausdorffMeasure_singleton_zero (d : ℝ) (hd : 0 < d) (x : ℝ) :
    Measure.hausdorffMeasure d ({x} : Set ℝ) = 0 := by
  refine hausdorffMeasure_eq_zero_of_covers d hd {x} fun r hr => ?_
  refine ⟨1, fun _ => {x}, ?_, ?_, ?_⟩
  · intro y hy; exact mem_iUnion.mpr ⟨0, hy⟩
  · intro _; simp
  · simp [ENNReal.zero_rpow_of_pos hd]

lemma hausdorffMeasure_affine_image_zero (d : ℝ) (hd : 0 < d) (a L : ℝ) {S : Set ℝ}
    (hS : Measure.hausdorffMeasure d S = 0) :
    Measure.hausdorffMeasure d ((fun t => a + L * t) '' S) = 0 := by
  let K_lip : ℝ≥0 := ⟨|L|, abs_nonneg L⟩
  have hlip : LipschitzWith K_lip (fun t : ℝ => a + L * t) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq]
    have heq : a + L * x - (a + L * y) = L * (x - y) := by ring
    rw [heq, abs_mul]
    exact le_rfl
  have hle := hlip.hausdorffMeasure_image_le hd.le S
  rw [hS, mul_zero] at hle
  exact le_antisymm hle bot_le

lemma hausdorffMeasure_Eg_zero (d : ℝ) (hd : 1 / 2 ≤ d) :
    Measure.hausdorffMeasure d Eg = 0 := by
  have hd0 : 0 < d := by linarith
  refine measure_union_null ?_ ?_
  · exact measure_iUnion_null fun m => hausdorffMeasure_singleton_zero d hd0 _
  · refine measure_iUnion_null fun m => ?_
    exact hausdorffMeasure_affine_image_zero d hd0 _ _ (hausdorffMeasure_C9_zero d hd)

lemma hausdorffMeasure_badSet_zero (d : ℝ) (hd : 1 / 2 ≤ d) :
    Measure.hausdorffMeasure d badSet = 0 := by
  have hd0 : 0 < d := by linarith
  refine measure_iUnion_null fun ⟨n, w⟩ => ?_
  refine measure_union_null (measure_union_null ?_ ?_) ?_
  · exact hausdorffMeasure_singleton_zero d hd0 _
  · have heq : (fun u => gapL w + u) = fun u => gapL w + 1 * u := by ext u; ring
    rw [heq]
    exact hausdorffMeasure_affine_image_zero d hd0 _ _ (hausdorffMeasure_Eg_zero d hd)
  · have heq : (fun u => gapR w - u) = fun u => gapR w + (-1) * u := by ext u; ring
    rw [heq]
    exact hausdorffMeasure_affine_image_zero d hd0 _ _ (hausdorffMeasure_Eg_zero d hd)

lemma I4_subset_prefix {N k : ℕ} (u : Fin (N + k) → Bool) :
    I4 u ⊆ I4 (fun i : Fin N => u ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right N k)⟩) := by
  induction k with
  | zero =>
    have heq : (fun i : Fin N => u ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right N 0)⟩) = u := by
      ext i; rfl
    rw [heq]
  | succ k ih =>
    let u' : Fin (N + k) → Bool := fun i => u i.castSucc
    have hu_eq : u = Fin.snoc u' (u (Fin.last (N + k))) := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp [u']
    have hpref : (fun i : Fin N => u' ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right N k)⟩) =
        (fun i : Fin N => u ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right N (k + 1))⟩) := by
      ext i; rfl
    rw [← hpref, hu_eq]
    exact (I4_snoc_subset u' _).trans (ih u')

lemma left4_mem_I4_prefix {M N : ℕ} (hNM : N ≤ M) (u : Fin M → Bool) :
    left4 u ∈ I4 (fun i : Fin N => u ⟨i.1, lt_of_lt_of_le i.2 hNM⟩) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  exact I4_subset_prefix u ⟨le_rfl, by linarith [show (0 : ℝ) < 1 / (4 : ℝ) ^ (N + k) by positivity]⟩

lemma hausdorffMeasure_K_half_ge :
    ENNReal.ofReal (1 / 2 : ℝ) ≤ Measure.hausdorffMeasure (1 / 2 : ℝ) K := by
  rw [Measure.hausdorffMeasure_apply]
  refine le_iSup₂_of_le (ENNReal.ofReal (1 / 4 : ℝ)) (by positivity) ?_
  refine le_iInf₂ fun t hsub => le_iInf fun hdiam => ?_
  have hsum_ge : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (1 / 2 : ℝ) ≤
        (∑' i : ℕ, ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ (1 / 2 : ℝ)) + ENNReal.ofReal ε := by
    classical
    intro ε hε
    let δ : ℕ → ℝ := fun i => (ε / (2 : ℝ) ^ (i + 1)) ^ 2 / 2
    have hδ_pos : ∀ i, 0 < δ i := fun i => by dsimp only [δ]; positivity
    let V : ℕ → Set ℝ := fun i => Metric.thickening (δ i) (t i)
    have hV_open : ∀ i, IsOpen (V i) := fun i => Metric.isOpen_thickening
    have hK_cov : K ⊆ ⋃ i : ℕ, V i :=
      hsub.trans (iUnion_mono fun i => Metric.self_subset_thickening (hδ_pos i) (t i))
    obtain ⟨s, hs⟩ := isCompact_K.elim_finite_subcover V hV_open hK_cov
    let s' := s.filter fun i => (t i).Nonempty
    have hK_cov' : K ⊆ ⋃ i ∈ s', V i := by
      intro x hx
      obtain ⟨i, hi_s, hi_V⟩ := mem_iUnion₂.mp (hs hx)
      have hne : (t i).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        have : V i = ∅ := by simp [V, hempty]
        rw [this] at hi_V
        exact hi_V
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi_s, hne⟩, hi_V⟩
    have hdiam_t_le : ∀ i, Metric.diam (t i) ≤ 1 / 4 := by
      intro i
      rw [Metric.diam]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (hdiam i)
    have hV_diam_le : ∀ i ∈ s', Metric.diam (V i) ≤ Metric.diam (t i) + 2 * δ i := by
      intro i hi
      have hne : (t i).Nonempty := (Finset.mem_filter.mp hi).2
      refine Metric.diam_le_of_forall_dist_le (by linarith [Metric.diam_nonneg (s := t i), hδ_pos i]) fun x hx y hy => ?_
      rw [Metric.mem_thickening_iff] at hx hy
      obtain ⟨x', hx', hxx'⟩ := hx
      obtain ⟨y', hy', hyy'⟩ := hy
      have hbd : Bornology.IsBounded (t i) := by
        rw [Metric.isBounded_iff_ediam_ne_top]
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam i)
      have hxy' : dist x' y' ≤ Metric.diam (t i) := Metric.dist_le_diam_of_mem hbd hx' hy'
      have htri : dist x y ≤ dist x x' + dist x' y' + dist y' y := by
        calc dist x y ≤ dist x y' + dist y' y := dist_triangle x y' y
          _ ≤ (dist x x' + dist x' y') + dist y' y := add_le_add (dist_triangle x x' y') le_rfl
      rw [dist_comm y' y] at htri
      linarith
    have hV_diam_pos : ∀ i ∈ s', 0 < Metric.diam (V i) := by
      intro i hi
      obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hi).2
      have hbd : Bornology.IsBounded (V i) := by
        have hbt : Bornology.IsBounded (t i) := by
          rw [Metric.isBounded_iff_ediam_ne_top]
          exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam i)
        exact hbt.thickening
      have hm1 : x₀ ∈ V i := Metric.self_subset_thickening (hδ_pos i) (t i) hx₀
      have hm2 : x₀ + δ i / 2 ∈ V i := by
        rw [Metric.mem_thickening_iff]
        refine ⟨x₀, hx₀, ?_⟩
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith [hδ_pos i])]
        linarith [hδ_pos i]
      have hd : dist (x₀ + δ i / 2) x₀ ≤ Metric.diam (V i) := Metric.dist_le_diam_of_mem hbd hm2 hm1
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith [hδ_pos i])] at hd
      linarith [hδ_pos i]
    have hsqrt_le : ∀ i ∈ s',
        Real.sqrt (Metric.diam (V i)) ≤ Real.sqrt (Metric.diam (t i)) + ε / (2 : ℝ) ^ (i + 1) := by
      intro i hi
      have h1 : Real.sqrt (Metric.diam (V i)) ≤ Real.sqrt (Metric.diam (t i) + 2 * δ i) :=
        Real.sqrt_le_sqrt (hV_diam_le i hi)
      have h2 : Real.sqrt (Metric.diam (t i) + 2 * δ i) ≤
          Real.sqrt (Metric.diam (t i)) + Real.sqrt (2 * δ i) := by
        have hnn1 : 0 ≤ Real.sqrt (Metric.diam (t i)) := Real.sqrt_nonneg _
        have hnn2 : 0 ≤ Real.sqrt (2 * δ i) := Real.sqrt_nonneg _
        rw [← Real.sqrt_sq (add_nonneg hnn1 hnn2)]
        refine Real.sqrt_le_sqrt ?_
        have hsq1 : Real.sqrt (Metric.diam (t i)) ^ 2 = Metric.diam (t i) :=
          Real.sq_sqrt Metric.diam_nonneg
        have hsq2 : Real.sqrt (2 * δ i) ^ 2 = 2 * δ i :=
          Real.sq_sqrt (by linarith [hδ_pos i])
        nlinarith
      have h3 : Real.sqrt (2 * δ i) = ε / (2 : ℝ) ^ (i + 1) := by
        dsimp only [δ]
        rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sqrt_sq (by positivity)]
      linarith
    have hsum_V : (1 / 2 : ℝ) ≤ ∑ i ∈ s', Real.sqrt (Metric.diam (V i)) := by
      by_cases hbig : ∃ i ∈ s', 1 / 4 ≤ Metric.diam (V i)
      · obtain ⟨i₀, hi₀, hge⟩ := hbig
        have hsq : 1 / 2 ≤ Real.sqrt (Metric.diam (V i₀)) := by
          have : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by norm_num
          rw [this]; exact Real.sqrt_le_sqrt hge
        have hle : Real.sqrt (Metric.diam (V i₀)) ≤ ∑ i ∈ s', Real.sqrt (Metric.diam (V i)) :=
          Finset.single_le_sum (f := fun j => Real.sqrt (Metric.diam (V j)))
            (fun j _ => Real.sqrt_nonneg _) hi₀
        linarith
      · push Not at hbig
        have hexN : ∀ i : ℕ, ∃ n : ℕ, i ∈ s' →
            1 / (4 : ℝ) ^ (n + 1) ≤ Metric.diam (V i) ∧ Metric.diam (V i) < 1 / (4 : ℝ) ^ n := by
          intro i
          by_cases hi : i ∈ s'
          · have hpos := hV_diam_pos i hi
            have hlt := hbig i hi
            have hex : ∃ m : ℕ, 1 / (4 : ℝ) ^ m ≤ Metric.diam (V i) := by
              obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 4 : ℝ) < 1)
              exact ⟨m, by rw [← one_div_pow]; exact hm.le⟩
            let m := Nat.find hex
            have hm_spec : 1 / (4 : ℝ) ^ m ≤ Metric.diam (V i) := Nat.find_spec hex
            have hm_pos : 0 < m := by
              by_contra h0
              have hm0 : m = 0 := by omega
              rw [hm0] at hm_spec; norm_num at hm_spec; linarith
            refine ⟨m - 1, fun _ => ?_⟩
            rw [show m - 1 + 1 = m by omega]
            refine ⟨hm_spec, ?_⟩
            have hnot := Nat.find_min hex (show m - 1 < m by omega)
            exact not_le.mp hnot
          · exact ⟨0, fun h => absurd h hi⟩
        choose N hN using hexN
        let M : ℕ := s'.sup N + 1
        have hNM : ∀ i ∈ s', N i ≤ M := fun i hi =>
          (Finset.le_sup hi).trans (Nat.le_succ _)
        have hcount : ∀ i ∈ s',
            (Finset.univ.filter fun u : Fin M → Bool => left4 u ∈ V i).card ≤ 2 ^ (M - N i) := by
          intro i hi
          let S_i := Finset.univ.filter fun u : Fin M → Bool => left4 u ∈ V i
          by_cases hne : S_i.Nonempty
          · obtain ⟨u₀, hu₀⟩ := hne
            have hu₀_in : left4 u₀ ∈ V i := (Finset.mem_filter.mp hu₀).2
            have hbd_V : Bornology.IsBounded (V i) := by
              have hbt : Bornology.IsBounded (t i) := by
                rw [Metric.isBounded_iff_ediam_ne_top]
                exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam i)
              exact hbt.thickening
            have hsame_pref : ∀ u ∈ S_i,
                (fun k : Fin (N i) => u ⟨k.1, lt_of_lt_of_le k.2 (hNM i hi)⟩) =
                (fun k : Fin (N i) => u₀ ⟨k.1, lt_of_lt_of_le k.2 (hNM i hi)⟩) := by
              intro u hu
              have hu_in : left4 u ∈ V i := (Finset.mem_filter.mp hu).2
              by_contra hne_pref
              have hsep := I4_sep hne_pref (left4_mem_I4_prefix (hNM i hi) u)
                (left4_mem_I4_prefix (hNM i hi) u₀)
              have hdle : |left4 u - left4 u₀| ≤ Metric.diam (V i) := by
                rw [← Real.dist_eq]; exact Metric.dist_le_diam_of_mem hbd_V hu_in hu₀_in
              have hlt := (hN i hi).2
              have h2eq : 2 / (4 : ℝ) ^ (N i) = 2 * (1 / (4 : ℝ) ^ (N i)) := by ring
              linarith [show (0 : ℝ) < 1 / (4 : ℝ) ^ (N i) by positivity]
            let tailMap : (Fin M → Bool) → (Fin (M - N i) → Bool) :=
              fun u k => u ⟨N i + k.1, by omega⟩
            have hinj : Set.InjOn tailMap (S_i : Set (Fin M → Bool)) := by
              intro u₁ hu₁ u₂ hu₂ heq
              have hp1 := hsame_pref u₁ hu₁
              have hp2 := hsame_pref u₂ hu₂
              have hp : ∀ k : Fin (N i), u₁ ⟨k.1, lt_of_lt_of_le k.2 (hNM i hi)⟩ =
                  u₂ ⟨k.1, lt_of_lt_of_le k.2 (hNM i hi)⟩ := fun k => by
                rw [congrFun hp1 k, congrFun hp2 k]
              ext j
              by_cases hj : j.1 < N i
              · exact hp ⟨j.1, hj⟩
              · have hsub_lt : j.1 - N i < M - N i := by omega
                have h := congrFun heq ⟨j.1 - N i, hsub_lt⟩
                have hidx : (⟨N i + (j.1 - N i), by omega⟩ : Fin M) = j := by
                  apply Fin.ext; dsimp; omega
                simpa [tailMap, hidx] using h
            calc S_i.card = (S_i.image tailMap).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.univ : Finset (Fin (M - N i) → Bool)).card :=
                Finset.card_le_card (Finset.subset_univ _)
              _ = 2 ^ (M - N i) := by simp
          · change S_i.card ≤ 2 ^ (M - N i)
            rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
            exact Nat.zero_le _
        have htotal_cov : (Finset.univ : Finset (Fin M → Bool)) ⊆
            s'.biUnion fun i => Finset.univ.filter fun u : Fin M → Bool => left4 u ∈ V i := by
          intro u _
          obtain ⟨i, hi_s', hi_V⟩ := mem_iUnion₂.mp (hK_cov' (left4_mem_K u))
          exact Finset.mem_biUnion.mpr ⟨i, hi_s', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_V⟩⟩
        have hcard_le : 2 ^ M ≤ ∑ i ∈ s', 2 ^ (M - N i) := by
          calc 2 ^ M = (Finset.univ : Finset (Fin M → Bool)).card := by simp
            _ ≤ (s'.biUnion fun i => Finset.univ.filter fun u : Fin M → Bool => left4 u ∈ V i).card :=
              Finset.card_le_card htotal_cov
            _ ≤ ∑ i ∈ s', (Finset.univ.filter fun u : Fin M → Bool => left4 u ∈ V i).card :=
              Finset.card_biUnion_le
            _ ≤ ∑ i ∈ s', 2 ^ (M - N i) := Finset.sum_le_sum hcount
        have hcard_real : (2 : ℝ) ^ M ≤ ∑ i ∈ s', (2 : ℝ) ^ (M - N i) := by
          exact_mod_cast hcard_le
        have hdiv : (1 : ℝ) ≤ ∑ i ∈ s', (1 / 2 : ℝ) ^ (N i) := by
          have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
          have h1 := div_le_div_of_nonneg_right hcard_real h2M.le
          rw [div_self h2M.ne', Finset.sum_div] at h1
          refine h1.trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
          have hNM_i := hNM i hi
          have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ (M - N i) * (2 : ℝ) ^ (N i) := by
            rw [← pow_add, Nat.sub_add_cancel hNM_i]
          rw [hpow, div_mul_eq_div_div, div_self (by positivity : (2 : ℝ) ^ (M - N i) ≠ 0),
            one_div, ← inv_pow, one_div]
        have hterm_le : ∀ i ∈ s', (1 / 2 : ℝ) ^ (N i) ≤ 2 * Real.sqrt (Metric.diam (V i)) := by
          intro i hi
          have hlo := (hN i hi).1
          have hsq : Real.sqrt (1 / (4 : ℝ) ^ (N i + 1)) ≤ Real.sqrt (Metric.diam (V i)) :=
            Real.sqrt_le_sqrt hlo
          have heq : Real.sqrt (1 / (4 : ℝ) ^ (N i + 1)) = (1 / 2 : ℝ) ^ (N i + 1) := by
            have h4 : 1 / (4 : ℝ) ^ (N i + 1) = ((1 / 2 : ℝ) ^ (N i + 1)) ^ 2 := by
              rw [one_div, ← inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
            rw [h4, Real.sqrt_sq (by positivity)]
          rw [heq, pow_succ] at hsq
          linarith
        have hsum2 : (1 : ℝ) ≤ 2 * ∑ i ∈ s', Real.sqrt (Metric.diam (V i)) := by
          rw [Finset.mul_sum]
          exact hdiv.trans (Finset.sum_le_sum hterm_le)
        linarith
    have hgeom_eps : ∑ i ∈ s', ε / (2 : ℝ) ^ (i + 1) ≤ ε := by
      let K_max := s'.sup id + 1
      have hsub_rng : s' ⊆ Finset.range K_max := fun i hi =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
      have h1 : ∑ i ∈ s', ε / (2 : ℝ) ^ (i + 1) ≤ ∑ i ∈ Finset.range K_max, ε / (2 : ℝ) ^ (i + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun _ _ _ => by positivity
      have h2 : ∑ i ∈ Finset.range K_max, ε / (2 : ℝ) ^ (i + 1) =
          (ε / 2) * ∑ i ∈ Finset.range K_max, (1 / 2 : ℝ) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ', one_div, inv_pow]; ring
      rw [h2, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)] at h1
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K_max := by positivity
      have hle2 : ((1 / 2 : ℝ) ^ K_max - 1) / ((1 / 2 : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff_of_neg (by norm_num)]; linarith
      nlinarith
    have hreal_bound : (1 / 2 : ℝ) ≤ (∑ i ∈ s', Real.sqrt (Metric.diam (t i))) + ε := by
      have h1 : ∑ i ∈ s', Real.sqrt (Metric.diam (V i)) ≤
          (∑ i ∈ s', Real.sqrt (Metric.diam (t i))) + ∑ i ∈ s', ε / (2 : ℝ) ^ (i + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hsqrt_le
      linarith
    have hconv : ENNReal.ofReal (∑ i ∈ s', Real.sqrt (Metric.diam (t i))) =
        ∑ i ∈ s', ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.sqrt_nonneg _)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : (t i).Nonempty := (Finset.mem_filter.mp hi).2
      rw [iSup_pos hne]
      have hntop : Metric.ediam (t i) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam i)
      rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg (by norm_num),
        Metric.diam, ENNReal.ofReal_toReal hntop]
    calc ENNReal.ofReal (1 / 2 : ℝ)
        ≤ ENNReal.ofReal ((∑ i ∈ s', Real.sqrt (Metric.diam (t i))) + ε) :=
          ENNReal.ofReal_le_ofReal hreal_bound
      _ = ENNReal.ofReal (∑ i ∈ s', Real.sqrt (Metric.diam (t i))) + ENNReal.ofReal ε :=
          ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) hε.le
      _ = (∑ i ∈ s', ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ (1 / 2 : ℝ)) + ENNReal.ofReal ε := by
          rw [hconv]
      _ ≤ (∑' i : ℕ, ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ (1 / 2 : ℝ)) + ENNReal.ofReal ε :=
          add_le_add (ENNReal.sum_le_tsum s') le_rfl
  by_contra hlt
  push Not at hlt
  have hntop : (∑' i : ℕ, ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ (1 / 2 : ℝ)) ≠ ⊤ :=
    ne_top_of_lt (lt_of_lt_of_le hlt (le_of_lt ENNReal.ofReal_lt_top))
  have htr : (∑' i : ℕ, ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ (1 / 2 : ℝ)).toReal < 1 / 2 := by
    have := (ENNReal.toReal_lt_toReal hntop ENNReal.ofReal_ne_top).mpr hlt
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  let ε := (1 / 2 - (∑' i : ℕ, ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ (1 / 2 : ℝ)).toReal) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have h1 := hsum_ge ε hε
  have h2 : (∑' i : ℕ, ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ (1 / 2 : ℝ)) + ENNReal.ofReal ε <
      ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_toReal hntop, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by dsimp only [ε]; linarith)
  exact not_lt_of_ge h1 h2

lemma hausdorffMeasure_K_inter_Ioo_pos :
    0 < Measure.hausdorffMeasure (1 / 2 : ℝ) (K ∩ Ioo (0 : ℝ) 1) := by
  have hsub : K ⊆ (K ∩ Ioo (0 : ℝ) 1) ∪ ({(0 : ℝ)} ∪ {(1 : ℝ)}) := by
    intro x hx
    obtain ⟨w0, hw0⟩ := mem_iUnion.mp (mem_iInter.mp hx 0)
    have hx01 : x ∈ Icc (0 : ℝ) 1 := by simpa [I4, left4] using hw0
    rcases eq_or_lt_of_le hx01.1 with rfl | hgt0
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le hx01.2 with rfl | hlt1
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨hx, hgt0, hlt1⟩
  have hle : Measure.hausdorffMeasure (1 / 2 : ℝ) K ≤
      Measure.hausdorffMeasure (1 / 2 : ℝ) ((K ∩ Ioo (0 : ℝ) 1) ∪ ({(0 : ℝ)} ∪ {(1 : ℝ)})) :=
    measure_mono hsub
  have hu1 : Measure.hausdorffMeasure (1 / 2 : ℝ) ({(0 : ℝ)} ∪ {(1 : ℝ)}) ≤
      Measure.hausdorffMeasure (1 / 2 : ℝ) {(0 : ℝ)} + Measure.hausdorffMeasure (1 / 2 : ℝ) {(1 : ℝ)} :=
    measure_union_le _ _
  have hu : Measure.hausdorffMeasure (1 / 2 : ℝ) ((K ∩ Ioo (0 : ℝ) 1) ∪ ({(0 : ℝ)} ∪ {(1 : ℝ)})) ≤
      Measure.hausdorffMeasure (1 / 2 : ℝ) (K ∩ Ioo (0 : ℝ) 1) +
        (Measure.hausdorffMeasure (1 / 2 : ℝ) {(0 : ℝ)} + Measure.hausdorffMeasure (1 / 2 : ℝ) {(1 : ℝ)}) :=
    (measure_union_le _ _).trans (add_le_add le_rfl hu1)
  rw [hausdorffMeasure_singleton_zero (1 / 2) (by norm_num) 0,
    hausdorffMeasure_singleton_zero (1 / 2) (by norm_num) 1, add_zero, add_zero] at hu
  have hge := hausdorffMeasure_K_half_ge.trans (hle.trans hu)
  exact lt_of_lt_of_le (by positivity) hge

end HausdorffEstimates

section MainDisproof

lemma hausdorffMeasure_preimage_e1 (d : ℝ) (S : Set ℝ) :
    Measure.hausdorffMeasure d (e1 ⁻¹' S) = Measure.hausdorffMeasure d S := by
  calc Measure.hausdorffMeasure d (e1 ⁻¹' S)
      = Measure.hausdorffMeasure d (e1 '' (e1 ⁻¹' S)) :=
        (e1.isometry.hausdorffMeasure_image (Or.inr e1.surjective) (e1 ⁻¹' S)).symm
    _ = Measure.hausdorffMeasure d S := by rw [e1.surjective.image_preimage S]

lemma main_disproof : ¬ (∀ (n : ℕ) (k : ℝ), 0 ≤ k → k < (n : ℝ) →
      ∀ (Ω : Set (OMA.S_mo_472391.Euclidean n)) (f : OMA.S_mo_472391.Euclidean n → ℝ),
        IsOpen Ω → ContinuousOn f Ω →
        (∀ᵐ x ∂((Measure.hausdorffMeasure k).restrict Ω), DifferentiableAt ℝ f x) →
        eLpNormEssSup (fderiv ℝ f) ((Measure.hausdorffMeasure k).restrict Ω) =
          eLpNormEssSup (fderiv ℝ f) ((Measure.hausdorffMeasure (n : ℝ)).restrict Ω)) := by
  intro hmain
  let Ω : Set (OMA.S_mo_472391.Euclidean 1) := e1 ⁻¹' Ioo (0 : ℝ) 1
  let f : OMA.S_mo_472391.Euclidean 1 → ℝ := fun x => fReal (e1 x)
  have hΩ_open : IsOpen Ω := isOpen_Ioo.preimage e1.continuous
  have hf_cont : ContinuousOn f Ω :=
    continuousOn_fReal.comp e1.continuous.continuousOn (fun _ hx => hx)
  have hf_ae_diff : ∀ᵐ x ∂((Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict Ω),
      DifferentiableAt ℝ f x := by
    rw [ae_restrict_iff' hΩ_open.measurableSet]
    have hnull : Measure.hausdorffMeasure (1 / 2 : ℝ) (e1 ⁻¹' badSet) = 0 := by
      rw [hausdorffMeasure_preimage_e1, hausdorffMeasure_badSet_zero (1 / 2) le_rfl]
    have hae_not : ∀ᵐ x ∂(Measure.hausdorffMeasure (1 / 2 : ℝ)), x ∉ e1 ⁻¹' badSet :=
      compl_mem_ae_iff.mpr hnull
    filter_upwards [hae_not] with x hx hΩx
    by_cases hxK : e1 x ∈ K
    · exact (hasFDerivAt_comp_e1 (hasDerivAt_fReal_of_mem_K hxK hΩx)).differentiableAt
    · exact (hasFDerivAt_comp_e1 (hasDerivAt_fReal_zero_outside hΩx hxK hx)).differentiableAt
  have heq := hmain 1 (1 / 2 : ℝ) (by norm_num) (by norm_num) Ω f hΩ_open hf_cont hf_ae_diff
  -- RHS is 0 since fderiv f = 0 H^1-a.e. on Omega
  have hrhs : eLpNormEssSup (fderiv ℝ f) ((Measure.hausdorffMeasure ((1 : ℕ) : ℝ)).restrict Ω) = 0 := by
    rw [Nat.cast_one]
    have hnull : Measure.hausdorffMeasure (1 : ℝ) (e1 ⁻¹' (K ∪ badSet)) = 0 := by
      rw [hausdorffMeasure_preimage_e1]
      exact measure_union_null hausdorffMeasure_K_one_zero (hausdorffMeasure_badSet_zero 1 (by norm_num))
    have hae0 : ∀ᵐ x ∂((Measure.hausdorffMeasure (1 : ℝ)).restrict Ω), fderiv ℝ f x = 0 := by
      rw [ae_restrict_iff' hΩ_open.measurableSet]
      have hae_not : ∀ᵐ x ∂(Measure.hausdorffMeasure (1 : ℝ)), x ∉ e1 ⁻¹' (K ∪ badSet) :=
        compl_mem_ae_iff.mpr hnull
      filter_upwards [hae_not] with x hx hΩx
      have hxK : e1 x ∉ K := fun h => hx (Or.inl h)
      have hxB : e1 x ∉ badSet := fun h => hx (Or.inr h)
      have hd := hasFDerivAt_comp_e1 (hasDerivAt_fReal_zero_outside hΩx hxK hxB)
      rw [zero_smul] at hd
      exact hd.fderiv
    refine le_antisymm ?_ bot_le
    have hle : eLpNormEssSup (fderiv ℝ f) ((Measure.hausdorffMeasure (1 : ℝ)).restrict Ω) ≤
        ENNReal.ofReal 0 :=
      eLpNormEssSup_le_of_ae_bound (by
        filter_upwards [hae0] with x hx
        rw [hx, norm_zero])
    simpa using hle
  -- LHS >= 1 since ‖fderiv f x‖ = 1 on e1⁻¹'(K ∩ Ioo 0 1), which has positive H^(1/2)-measure
  have hlhs : (1 : ℝ≥0∞) ≤ eLpNormEssSup (fderiv ℝ f)
      ((Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict Ω) := by
    by_contra hlt
    push Not at hlt
    have hae : ∀ᵐ x ∂((Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict Ω),
        ‖fderiv ℝ f x‖ₑ ≤ eLpNormEssSup (fderiv ℝ f)
          ((Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict Ω) :=
      ae_le_eLpNormEssSup
    have hsub : e1 ⁻¹' (K ∩ Ioo (0 : ℝ) 1) ⊆
        {x | ¬ (‖fderiv ℝ f x‖ₑ ≤ eLpNormEssSup (fderiv ℝ f)
          ((Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict Ω))} := by
      intro x ⟨hxK, hx01⟩ hle
      have hnorm : ‖fderiv ℝ f x‖ = 1 := by
        rw [fderiv_comp_e1_norm (hasDerivAt_fReal_of_mem_K hxK hx01)]
        norm_num
      have hen : ‖fderiv ℝ f x‖ₑ = 1 := by
        rw [← ofReal_norm, hnorm, ENNReal.ofReal_one]
      rw [hen] at hle
      exact not_lt_of_ge hle hlt
    have hzero : ((Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict Ω) (e1 ⁻¹' (K ∩ Ioo (0 : ℝ) 1)) = 0 :=
      measure_mono_null hsub (ae_iff.mp hae)
    rw [Measure.restrict_apply' hΩ_open.measurableSet] at hzero
    have hinter : e1 ⁻¹' (K ∩ Ioo (0 : ℝ) 1) ∩ Ω = e1 ⁻¹' (K ∩ Ioo (0 : ℝ) 1) := by
      ext x; simp [Ω]
    rw [hinter, hausdorffMeasure_preimage_e1] at hzero
    exact hausdorffMeasure_K_inter_Ioo_pos.ne' hzero
  rw [heq, hrhs] at hlhs
  exact not_lt_of_ge hlhs one_pos

end MainDisproof

end Mo472391Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472391.main) :=
  Mo472391Disproof.main_disproof

