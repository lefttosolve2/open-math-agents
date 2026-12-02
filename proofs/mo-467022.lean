import OMAStatements.S_mo_467022

namespace MO467022Proof

open OMA.S_mo_467022
open MeasureTheory ProbabilityTheory Metric
open scoped Pointwise

private lemma prob_unifSphere {n : ℕ} (hn : 2 ≤ n) :
    IsProbabilityMeasure (unifSphere n) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hfin : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  have hpos_ball : 0 < (volume : Measure E) (ball (0 : E) 1) :=
    isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩
  have hlt_ball : (volume : Measure E) (ball (0 : E) 1) < ⊤ := measure_ball_lt_top
  have hne0 : (volume : Measure E).toSphere Set.univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ, hfin]
    have hn0 : (n : ENNReal) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact mul_ne_zero hn0 hpos_ball.ne'
  have hne_top : (volume : Measure E).toSphere Set.univ ≠ ⊤ := by
    rw [Measure.toSphere_apply_univ, hfin]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hlt_ball.ne
  refine ⟨?_⟩
  simp only [unifSphere, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne0 hne_top

private lemma eval_continuous {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => MvPolynomial.eval (fun i => x i) P) := by
  have hcoord : Continuous (fun (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) => x i) :=
    continuous_pi fun i => (EuclideanSpace.proj i).continuous
  exact (MvPolynomial.continuous_eval P).comp hcoord

private lemma evalS_continuous {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Continuous (evalS P) := by
  unfold evalS
  exact (eval_continuous P).comp continuous_subtype_val

private lemma exists_max_on_sphere {n : ℕ} (hn : 2 ≤ n) (P : MvPolynomial (Fin n) ℝ) :
    ∃ x₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |evalS P x| ≤ |evalS P x₀| := by
  let E := EuclideanSpace ℝ (Fin n)
  have hne : (sphere (0 : E) 1).Nonempty := by
    refine ⟨PiLp.single 2 ⟨0, by omega⟩ (1 : ℝ), ?_⟩
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single]
    norm_num
  haveI : Nonempty (sphere (0 : E) 1) := hne.to_subtype
  have hcomp : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hcont : Continuous (fun x : sphere (0 : E) 1 => |evalS P x|) :=
    (evalS_continuous P).abs
  exact (IsCompact.exists_isMaxOn isCompact_univ Set.univ_nonempty hcont.continuousOn).imp
    fun _ hx₀ x => hx₀.2 (Set.mem_univ x)

private lemma exists_ge_one_of_variance_eq_one {n : ℕ} (hn : 2 ≤ n)
    (P : MvPolynomial (Fin n) ℝ) (hvar : variance (evalS P) (unifSphere n) = 1) :
    ∃ x₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, 1 ≤ |evalS P x₀| := by
  haveI := prob_unifSphere hn
  obtain ⟨x₀, hx₀⟩ := exists_max_on_sphere hn P
  refine ⟨x₀, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hcont : Continuous (evalS P) := evalS_continuous P
  have hmem : MemLp (evalS P) 2 (unifSphere n) := by
    refine MemLp.of_bound hcont.aestronglyMeasurable |evalS P x₀| ?_
    exact Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hx₀ x
  have hle_sq : ∫ x, (evalS P ^ 2) x ∂(unifSphere n) ≤ |evalS P x₀| ^ 2 := by
    have hpt : ∀ x, (evalS P ^ 2) x ≤ |evalS P x₀| ^ 2 := by
      intro x
      simp only [Pi.pow_apply]
      rw [← sq_abs (evalS P x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx₀ x) 2
    calc ∫ x, (evalS P ^ 2) x ∂(unifSphere n)
        ≤ ∫ _, |evalS P x₀| ^ 2 ∂(unifSphere n) :=
          integral_mono hmem.integrable_sq (integrable_const _) hpt
      _ = |evalS P x₀| ^ 2 := by simp
  have hvar_le : variance (evalS P) (unifSphere n) ≤ |evalS P x₀| ^ 2 := by
    rw [variance_eq_sub hmem]
    linarith [sq_nonneg (∫ x, evalS P x ∂(unifSphere n))]
  have hsq_lt : |evalS P x₀| ^ 2 < 1 := by nlinarith [abs_nonneg (evalS P x₀)]
  linarith

private lemma totalDegree_ne_zero_of_variance_eq_one {n : ℕ} (hn : 2 ≤ n)
    (P : MvPolynomial (Fin n) ℝ) (hvar : variance (evalS P) (unifSphere n) = 1) :
    P.totalDegree ≠ 0 := by
  intro hd0
  haveI := prob_unifSphere hn
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd0
  have hev : evalS P = fun _ => P.coeff 0 := by
    ext x
    unfold evalS
    conv_lhs => rw [hd0]
    simp
  have hmem : MemLp (fun _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => P.coeff 0) 2 (unifSphere n) :=
    memLp_const _
  rw [hev, variance_eq_sub hmem] at hvar
  simp [Pi.pow_apply] at hvar

private lemma exists_ortho_basis_with_first {n : ℕ} [NeZero n]
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : ‖x₀‖ = 1) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), b 0 = x₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hortho : Orthonormal ℝ (Subtype.val : ({x₀} : Set E) → E) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Set.mem_singleton_iff] at ha hb
    subst ha hb
    simp [real_inner_self_eq_norm_sq, hx₀]
  obtain ⟨u, b₀, hsub, hb₀⟩ := hortho.exists_orthonormalBasis_extension
  have hu_card : Fintype.card u = n := by
    rw [← Module.finrank_eq_card_basis b₀.toBasis, finrank_euclideanSpace_fin]
  have hx₀_mem : x₀ ∈ u := hsub (Set.mem_singleton x₀)
  let e0 : Fin n ≃ u := (Fintype.equivFinOfCardEq hu_card).symm
  let i0 : Fin n := e0.symm ⟨x₀, hx₀_mem⟩
  let swap0 : Fin n ≃ Fin n := Equiv.swap 0 i0
  let e : Fin n ≃ u := swap0.trans e0
  refine ⟨b₀.reindex e.symm, ?_⟩
  have hb0' : b₀ ⟨x₀, hx₀_mem⟩ = x₀ := congr_fun hb₀ ⟨x₀, hx₀_mem⟩
  simpa [OrthonormalBasis.reindex_apply, e, swap0, i0, e0] using hb0'

private noncomputable def N2 (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, (MvPolynomial.X i) ^ 2

private lemma eval_N2 {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (fun i => x i) (N2 n) = ‖x‖ ^ 2 := by
  simp only [N2, map_sum, map_pow, MvPolynomial.eval_X, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private noncomputable def homogEven {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ s ∈ P.support, if Even (s.sum fun _ k => k) then
    MvPolynomial.C (P.coeff s) * MvPolynomial.monomial s 1 *
      (N2 n) ^ ((2 * d - s.sum fun _ k => k) / 2)
  else 0

private noncomputable def homogOdd {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ s ∈ P.support, if Odd (s.sum fun _ k => k) then
    MvPolynomial.C (P.coeff s) * MvPolynomial.monomial s 1 *
      (N2 n) ^ ((2 * d + 1 - s.sum fun _ k => k) / 2)
  else 0

private lemma isHomogeneous_N2 (n : ℕ) : (N2 n).IsHomogeneous 2 := by
  unfold N2
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (MvPolynomial.isHomogeneous_X (ℝ) i).pow 2

private lemma isHomogeneous_homogEven {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) ℝ)
    (hdeg : P.totalDegree ≤ d) : (homogEven d P).IsHomogeneous (2 * d) := by
  unfold homogEven
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  split_ifs with heven
  · have hsdeg : s.sum (fun _ k => k) ≤ d :=
      le_trans (MvPolynomial.le_totalDegree hs) hdeg
    have hsub : s.sum (fun _ k => k) + 2 * ((2 * d - s.sum (fun _ k => k)) / 2) = 2 * d := by
      rcases heven with ⟨k, hk⟩
      omega
    have hm : (MvPolynomial.C (P.coeff s) * MvPolynomial.monomial s (1 : ℝ)).IsHomogeneous
        (s.sum fun _ k => k) := by
      have h1 : (MvPolynomial.monomial s (1 : ℝ)).IsHomogeneous (s.sum fun _ k => k) :=
        MvPolynomial.isHomogeneous_monomial (1 : ℝ) (rfl : Finsupp.degree s = _)
      simpa using (MvPolynomial.isHomogeneous_C (Fin n) (P.coeff s)).mul h1
    simpa [hsub] using hm.mul ((isHomogeneous_N2 n).pow ((2 * d - s.sum fun _ k => k) / 2))
  · exact MvPolynomial.isHomogeneous_zero _ _ _

private lemma isHomogeneous_homogOdd {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) ℝ)
    (hdeg : P.totalDegree ≤ d) : (homogOdd d P).IsHomogeneous (2 * d + 1) := by
  unfold homogOdd
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  split_ifs with hodd
  · have hsdeg : s.sum (fun _ k => k) ≤ d :=
      le_trans (MvPolynomial.le_totalDegree hs) hdeg
    have hsub : s.sum (fun _ k => k) + 2 * ((2 * d + 1 - s.sum (fun _ k => k)) / 2) =
        2 * d + 1 := by
      rcases hodd with ⟨k, hk⟩
      omega
    have hm : (MvPolynomial.C (P.coeff s) * MvPolynomial.monomial s (1 : ℝ)).IsHomogeneous
        (s.sum fun _ k => k) := by
      have h1 : (MvPolynomial.monomial s (1 : ℝ)).IsHomogeneous (s.sum fun _ k => k) :=
        MvPolynomial.isHomogeneous_monomial (1 : ℝ) (rfl : Finsupp.degree s = _)
      simpa using (MvPolynomial.isHomogeneous_C (Fin n) (P.coeff s)).mul h1
    simpa [hsub] using hm.mul ((isHomogeneous_N2 n).pow ((2 * d + 1 - s.sum fun _ k => k) / 2))
  · exact MvPolynomial.isHomogeneous_zero _ _ _

private lemma eval_homogEven_sphere {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    MvPolynomial.eval (fun i => x i) (homogEven d P) +
      MvPolynomial.eval (fun i => x i) (homogOdd d P) =
      MvPolynomial.eval (fun i => x i) P := by
  have hn2 : MvPolynomial.eval (fun i => x i) (N2 n) = 1 := by
    rw [eval_N2, hx, one_pow]
  unfold homogEven homogOdd
  simp only [map_sum, ← Finset.sum_add_distrib]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases Nat.even_or_odd (s.sum fun _ k => k) with hev | hod
  · have hnot : ¬ Odd (s.sum fun _ k => k) := Nat.not_odd_iff_even.mpr hev
    simp [hev, hnot, hn2, MvPolynomial.eval_monomial]
  · have hnot : ¬ Even (s.sum fun _ k => k) := Nat.not_even_iff_odd.mpr hod
    simp [hod, hnot, hn2, MvPolynomial.eval_monomial]

private lemma eval_smul_homog {n k : ℕ} (F : MvPolynomial (Fin n) ℝ)
    (hF : F.IsHomogeneous k) (r : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval (fun i => r * x i) F = r ^ k * MvPolynomial.eval x F := by
  conv_lhs => rw [F.as_sum, map_sum]
  conv_rhs => rw [F.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg_s : s.sum (fun _ c => c) = k := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hs) (hF.coeff_eq_zero hne)
  simp only [MvPolynomial.eval_monomial]
  have hprod : (s.prod fun i e => (r * x i) ^ e) = r ^ k * (s.prod fun i e => x i ^ e) := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have : ∑ i ∈ s.support, s i = k := hdeg_s
    rw [this]
  rw [hprod]
  ring

private lemma eval_homog_neg {n : ℕ} {k : ℕ} (F : MvPolynomial (Fin n) ℝ)
    (hF : F.IsHomogeneous k) (x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (fun i => (-x) i) F = (-1 : ℝ) ^ k * MvPolynomial.eval (fun i => x i) F := by
  have h1 : (fun i => (-x) i) = (fun i => (-1 : ℝ) * x i) := by
    ext i
    simp [PiLp.neg_apply]
  rw [h1]
  exact eval_smul_homog F hF (-1) (fun i => x i)

private lemma eval_anti_product {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) ℝ)
    (hdeg : P.totalDegree ≤ d) (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    let R := N2 n * (homogEven d P) ^ 2 - (homogOdd d P) ^ 2
    MvPolynomial.eval (fun i => x i) R =
      MvPolynomial.eval (fun i => x i) P * MvPolynomial.eval (fun i => (-x) i) P := by
  intro R
  have hev := eval_homogEven_sphere d P x hx
  have hnx : ‖-x‖ = 1 := by simpa using hx
  have hev_neg := eval_homogEven_sphere d P (-x) hnx
  have hE : MvPolynomial.eval (fun i => (-x) i) (homogEven d P) =
      MvPolynomial.eval (fun i => x i) (homogEven d P) := by
    rw [eval_homog_neg _ (isHomogeneous_homogEven d P hdeg)]
    simp [pow_mul]
  have hO : MvPolynomial.eval (fun i => (-x) i) (homogOdd d P) =
      - MvPolynomial.eval (fun i => x i) (homogOdd d P) := by
    rw [eval_homog_neg _ (isHomogeneous_homogOdd d P hdeg)]
    simp [pow_add, pow_mul]
  have hn2 : MvPolynomial.eval (fun i => x i) (N2 n) = 1 := by
    rw [eval_N2, hx, one_pow]
  dsimp [R]
  simp only [map_sub, map_mul, map_pow, hn2, one_mul]
  have hev' : MvPolynomial.eval (fun i => x i) (homogEven d P) -
      MvPolynomial.eval (fun i => x i) (homogOdd d P) =
      MvPolynomial.eval (fun i => (-x) i) P := by
    rw [← hev_neg, hE, hO]
    ring
  have hneg_coord : ∀ i, (-x).ofLp i = -x.ofLp i := fun _ => rfl
  simp only [hneg_coord] at hev' ⊢
  rw [← hev, ← hev']
  ring

private lemma isHomogeneous_R {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) ℝ)
    (hdeg : P.totalDegree ≤ d) :
    (N2 n * (homogEven d P) ^ 2 - (homogOdd d P) ^ 2).IsHomogeneous (4 * d + 2) := by
  have h1 := (isHomogeneous_N2 n).mul ((isHomogeneous_homogEven d P hdeg).pow 2)
  have h2 := (isHomogeneous_homogOdd d P hdeg).pow 2
  have heq1 : 2 + (2 * d) * 2 = 4 * d + 2 := by ring
  have heq2 : (2 * d + 1) * 2 = 4 * d + 2 := by ring
  rw [heq1] at h1
  rw [heq2] at h2
  exact h1.sub h2

private lemma coeff_mul_of_natDegree_le {p q : Polynomial ℝ} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (m, n) ?_ ?_
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hcases : m < a ∨ n < b := by
      by_contra hle
      rw [not_or, not_lt, not_lt] at hle
      apply hne
      ext <;> omega
    rcases hcases with ha | hb
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp ha), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hb), mul_zero]
  · intro hnot
    exfalso
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hnot
    exact hnot rfl

private noncomputable def circleLift {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) ℝ)
    (x₀ y₀ : EuclideanSpace ℝ (Fin n)) : Polynomial ℝ :=
  ∑ s ∈ P.support, Polynomial.C (P.coeff s) *
    (Polynomial.X ^ 2 + 1) ^ (d - s.sum fun _ k => k) *
    ∏ i : Fin n, ((Polynomial.X ^ 2 - 1) * Polynomial.C (x₀ i) +
      2 * Polynomial.X * Polynomial.C (y₀ i)) ^ (s i)

private lemma circleLift_eval {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) ℝ)
    (hdeg : P.totalDegree ≤ d) (x₀ y₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    (circleLift d P x₀ y₀).eval u =
      (u ^ 2 + 1) ^ d * MvPolynomial.eval
        (fun i => ((u ^ 2 + 1)⁻¹ • ((u ^ 2 - 1) • x₀ + (2 * u) • y₀)) i) P := by
  have hpos : (u ^ 2 + 1) ≠ 0 := by positivity
  unfold circleLift
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_prod]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsdeg : s.sum (fun _ k => k) ≤ d := le_trans (MvPolynomial.le_totalDegree hs) hdeg
  rw [MvPolynomial.eval_monomial]
  have hprod_fin : (s.prod fun i e =>
      (((u ^ 2 + 1)⁻¹ • ((u ^ 2 - 1) • x₀ + (2 * u) • y₀)) i) ^ e) =
      ∏ i : Fin n, (((u ^ 2 + 1)⁻¹ • ((u ^ 2 - 1) • x₀ + (2 * u) • y₀)) i) ^ (s i) :=
    Finsupp.prod_fintype _ _ (fun _ => by simp)
  rw [hprod_fin]
  have hsum : (∑ i : Fin n, s i) = s.sum (fun _ k => k) :=
    (Finsupp.sum_fintype s (fun _ k => k) (fun _ => rfl)).symm
  have hprod : ∏ i : Fin n, (((u ^ 2 + 1)⁻¹ • ((u ^ 2 - 1) • x₀ + (2 * u) • y₀)) i) ^ (s i) =
      (u ^ 2 + 1)⁻¹ ^ (s.sum fun _ k => k) *
        ∏ i : Fin n, ((u ^ 2 - 1) * x₀ i + 2 * u * y₀ i) ^ (s i) := by
    have hcoord : ∀ i : Fin n, ((u ^ 2 + 1)⁻¹ • ((u ^ 2 - 1) • x₀ + (2 * u) • y₀)) i =
        (u ^ 2 + 1)⁻¹ * ((u ^ 2 - 1) * x₀ i + 2 * u * y₀ i) := by
      intro i
      change (u ^ 2 + 1)⁻¹ * ((u ^ 2 - 1) * x₀.ofLp i + 2 * u * y₀.ofLp i) =
        (u ^ 2 + 1)⁻¹ * ((u ^ 2 - 1) * x₀.ofLp i + 2 * u * y₀.ofLp i)
      rfl
    simp_rw [hcoord, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  rw [hprod]
  have hpow : (u ^ 2 + 1) ^ d * ((u ^ 2 + 1)⁻¹ ^ (s.sum fun _ k => k)) =
      (u ^ 2 + 1) ^ (d - s.sum fun _ k => k) := by
    have hsum_add : d = (s.sum fun _ k => k) + (d - s.sum fun _ k => k) :=
      (Nat.add_sub_cancel' hsdeg).symm
    have hne : (u ^ 2 + 1) ^ (s.sum fun _ k => k) ≠ 0 := pow_ne_zero _ hpos
    rw [inv_pow]
    conv_lhs => lhs; rw [hsum_add]
    rw [pow_add]
    field_simp
  calc P.coeff s * (u ^ 2 + 1) ^ (d - s.sum fun _ k => k) *
          ∏ x : Fin n, ((u ^ 2 - 1) * x₀ x + 2 * u * y₀ x) ^ s x
      = (u ^ 2 + 1) ^ (d - s.sum fun _ k => k) *
          (P.coeff s * ∏ x : Fin n, ((u ^ 2 - 1) * x₀ x + 2 * u * y₀ x) ^ s x) := by ring
    _ = (u ^ 2 + 1) ^ d * (u ^ 2 + 1)⁻¹ ^ (s.sum fun _ k => k) *
          (P.coeff s * ∏ x : Fin n, ((u ^ 2 - 1) * x₀ x + 2 * u * y₀ x) ^ s x) := by rw [← hpow]
    _ = (u ^ 2 + 1) ^ d * (P.coeff s * ((u ^ 2 + 1)⁻¹ ^ (s.sum fun _ k => k) *
          ∏ x : Fin n, ((u ^ 2 - 1) * x₀ x + 2 * u * y₀ x) ^ s x)) := by ring

private lemma natDegree_linear_quad_pow (a b : ℝ) (k : ℕ) :
    (((Polynomial.X ^ 2 - 1) * Polynomial.C a + 2 * Polynomial.X * Polynomial.C b) ^ k).natDegree ≤ 2 * k ∧
    (((Polynomial.X ^ 2 - 1) * Polynomial.C a + 2 * Polynomial.X * Polynomial.C b) ^ k).coeff (2 * k) = a ^ k := by
  have hp : ((Polynomial.X ^ 2 - 1) * Polynomial.C a + 2 * Polynomial.X * Polynomial.C b).natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have hx2 : (Polynomial.X ^ 2 - (1 : Polynomial ℝ)).natDegree ≤ 2 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
      simpa using hx2
    · refine le_trans Polynomial.natDegree_mul_le ?_
      simp
  have h1 : (((Polynomial.X ^ 2 - 1) * Polynomial.C a + 2 * Polynomial.X * Polynomial.C b) ^ k).natDegree ≤ 2 * k :=
    le_trans Polynomial.natDegree_pow_le (by nlinarith)
  have hc : ((Polynomial.X ^ 2 - 1) * Polynomial.C a + 2 * Polynomial.X * Polynomial.C b).coeff 2 = a := by
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have h2 : (((Polynomial.X ^ 2 - 1) * Polynomial.C a + 2 * Polynomial.X * Polynomial.C b) ^ k).coeff (2 * k) = a ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_succ]
      have hd1 : (((Polynomial.X ^ 2 - 1) * Polynomial.C a + 2 * Polynomial.X * Polynomial.C b) ^ k).natDegree ≤ 2 * k :=
        le_trans Polynomial.natDegree_pow_le (by nlinarith)
      rw [coeff_mul_of_natDegree_le hd1 hp, ih hd1, hc, pow_succ]
  exact ⟨h1, h2⟩

private lemma circleLift_natDegree {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) ℝ)
    (hdeg : P.totalDegree ≤ d) (x₀ y₀ : EuclideanSpace ℝ (Fin n)) :
    (circleLift d P x₀ y₀).natDegree ≤ 2 * d ∧
      (circleLift d P x₀ y₀).coeff (2 * d) = MvPolynomial.eval (fun i => x₀ i) P := by
  unfold circleLift
  have hterm : ∀ s ∈ P.support,
      (Polynomial.C (P.coeff s) * (Polynomial.X ^ 2 + 1) ^ (d - s.sum fun _ k => k) *
        ∏ i : Fin n, ((Polynomial.X ^ 2 - 1) * Polynomial.C (x₀ i) +
          2 * Polynomial.X * Polynomial.C (y₀ i)) ^ (s i)).natDegree ≤ 2 * d ∧
      (Polynomial.C (P.coeff s) * (Polynomial.X ^ 2 + 1) ^ (d - s.sum fun _ k => k) *
        ∏ i : Fin n, ((Polynomial.X ^ 2 - 1) * Polynomial.C (x₀ i) +
          2 * Polynomial.X * Polynomial.C (y₀ i)) ^ (s i)).coeff (2 * d) =
        P.coeff s * ∏ i : Fin n, (x₀ i) ^ (s i) := by
    intro s hs
    have hsdeg : s.sum (fun _ k => k) ≤ d := le_trans (MvPolynomial.le_totalDegree hs) hdeg
    have hX2_base : (Polynomial.X ^ 2 + (1 : Polynomial ℝ)).natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
    have hX2 : ((Polynomial.X ^ 2 + (1 : Polynomial ℝ)) ^ (d - s.sum fun _ k => k)).natDegree ≤
        2 * (d - s.sum fun _ k => k) := by
      calc ((Polynomial.X ^ 2 + (1 : Polynomial ℝ)) ^ (d - s.sum fun _ k => k)).natDegree
          ≤ (d - s.sum fun _ k => k) * (Polynomial.X ^ 2 + (1 : Polynomial ℝ)).natDegree :=
            Polynomial.natDegree_pow_le
        _ ≤ (d - s.sum fun _ k => k) * 2 := Nat.mul_le_mul_left _ hX2_base
        _ = 2 * (d - s.sum fun _ k => k) := Nat.mul_comm _ _
    have hX2c : ((Polynomial.X ^ 2 + (1 : Polynomial ℝ)) ^ (d - s.sum fun _ k => k)).coeff
        (2 * (d - s.sum fun _ k => k)) = 1 := by
      have hmon : (Polynomial.X ^ 2 + (1 : Polynomial ℝ)).Monic :=
        Polynomial.monic_X_pow_add (by simp : ((1 : Polynomial ℝ)).degree < (2 : ℕ))
      have hdeg2 : (Polynomial.X ^ 2 + (1 : Polynomial ℝ)).natDegree = 2 := by
        compute_degree!
      have := (hmon.pow (d - s.sum fun _ k => k)).leadingCoeff
      rwa [Polynomial.leadingCoeff, hmon.natDegree_pow, hdeg2, mul_comm] at this
    have hsum : (∑ i : Fin n, s i) = s.sum (fun _ k => k) :=
      (Finsupp.sum_fintype s (fun _ k => k) (fun _ => rfl)).symm
    have hprod_deg : (∏ i : Fin n, ((Polynomial.X ^ 2 - 1) * Polynomial.C (x₀ i) +
        2 * Polynomial.X * Polynomial.C (y₀ i)) ^ (s i)).natDegree ≤ 2 * (s.sum fun _ k => k) := by
      refine le_trans (Polynomial.natDegree_prod_le (Finset.univ : Finset (Fin n)) _) ?_
      calc ∑ i : Fin n, (((Polynomial.X ^ 2 - 1) * Polynomial.C (x₀ i) +
              2 * Polynomial.X * Polynomial.C (y₀ i)) ^ (s i)).natDegree
          ≤ ∑ i : Fin n, 2 * (s i) := by
            exact Finset.sum_le_sum fun i _ => (natDegree_linear_quad_pow (x₀ i) (y₀ i) (s i)).1
        _ = 2 * (s.sum fun _ k => k) := by
            rw [← Finset.mul_sum, hsum]
    have hprod_c : (∏ i : Fin n, ((Polynomial.X ^ 2 - 1) * Polynomial.C (x₀ i) +
        2 * Polynomial.X * Polynomial.C (y₀ i)) ^ (s i)).coeff (2 * (s.sum fun _ k => k)) =
        ∏ i : Fin n, (x₀ i) ^ (s i) := by
      have hgen : ∀ (S : Finset (Fin n)),
          (∏ i ∈ S, ((Polynomial.X ^ 2 - 1) * Polynomial.C (x₀ i) +
            2 * Polynomial.X * Polynomial.C (y₀ i)) ^ (s i)).natDegree ≤ 2 * ∑ i ∈ S, s i ∧
          (∏ i ∈ S, ((Polynomial.X ^ 2 - 1) * Polynomial.C (x₀ i) +
            2 * Polynomial.X * Polynomial.C (y₀ i)) ^ (s i)).coeff (2 * ∑ i ∈ S, s i) =
            ∏ i ∈ S, (x₀ i) ^ (s i) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, mul_add]
          have hfa := natDegree_linear_quad_pow (x₀ a) (y₀ a) (s a)
          refine ⟨le_trans Polynomial.natDegree_mul_le (by linarith [hfa.1, ih.1]), ?_⟩
          rw [coeff_mul_of_natDegree_le hfa.1 ih.1, hfa.2, ih.2]
      simpa [hsum] using (hgen Finset.univ).2
    have hd_sum : 2 * (d - s.sum fun _ k => k) + 2 * (s.sum fun _ k => k) = 2 * d := by omega
    refine ⟨?_, ?_⟩
    · calc (Polynomial.C (P.coeff s) * (Polynomial.X ^ 2 + 1) ^ (d - s.sum fun _ k => k) *
              ∏ i : Fin n, ((Polynomial.X ^ 2 - 1) * Polynomial.C (x₀ i) +
                2 * Polynomial.X * Polynomial.C (y₀ i)) ^ (s i)).natDegree
          ≤ (Polynomial.C (P.coeff s) * (Polynomial.X ^ 2 + 1) ^ (d - s.sum fun _ k => k)).natDegree +
              (∏ i : Fin n, ((Polynomial.X ^ 2 - 1) * Polynomial.C (x₀ i) +
                2 * Polynomial.X * Polynomial.C (y₀ i)) ^ (s i)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ ((Polynomial.C (P.coeff s)).natDegree +
              ((Polynomial.X ^ 2 + (1 : Polynomial ℝ)) ^ (d - s.sum fun _ k => k)).natDegree) +
              (2 * (s.sum fun _ k => k)) :=
            add_le_add Polynomial.natDegree_mul_le hprod_deg
        _ ≤ (0 + 2 * (d - s.sum fun _ k => k)) + 2 * (s.sum fun _ k => k) :=
            add_le_add (add_le_add (le_of_eq (Polynomial.natDegree_C _)) hX2) le_rfl
        _ = 2 * d := by omega
    · rw [mul_assoc, Polynomial.coeff_C_mul]
      rw [← hd_sum, coeff_mul_of_natDegree_le hX2 hprod_deg, hX2c, hprod_c, one_mul]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => (hterm s hs).1, ?_⟩
  rw [Polynomial.finsetSum_coeff]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [(hterm s hs).2, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp)]

private lemma norm_multiset_prod_eq (L : Multiset ℂ) :
    ‖L.prod‖ = (L.map (‖·‖)).prod := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih => simp [norm_mul, ih]

private lemma multiset_prod_ge_pow {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ L : Multiset ℝ, (∀ x ∈ L, δ ≤ x) → δ ^ L.card ≤ L.prod := by
  intro L
  induction L using Multiset.induction_on with
  | empty => intro _; simp
  | cons a L ih =>
    intro h
    have ha : δ ≤ a := h a (Multiset.mem_cons_self a L)
    have hL : ∀ x ∈ L, δ ≤ x := fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have ih' := ih hL
    rw [Multiset.card_cons, pow_succ, Multiset.prod_cons, mul_comm a L.prod]
    exact mul_le_mul ih' ha hδ (le_trans (pow_nonneg hδ _) ih')

private lemma multiset_prod_lt_pow {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ L : Multiset ℝ, L ≠ 0 → (∀ x ∈ L, δ < x) → δ ^ L.card < L.prod := by
  intro L
  induction L using Multiset.induction_on with
  | empty => intro h0 _; exact absurd rfl h0
  | cons a L ih =>
    intro _ hgt
    have ha : δ < a := hgt a (Multiset.mem_cons_self a L)
    by_cases hL0 : L = 0
    · subst hL0; simpa using ha
    · have hL : ∀ x ∈ L, δ < x := fun x hx => hgt x (Multiset.mem_cons_of_mem hx)
      have ih' := ih hL0 hL
      rw [Multiset.card_cons, pow_succ, Multiset.prod_cons, mul_comm a L.prod]
      exact mul_lt_mul_of_nonneg_of_pos' ih'.le ha hδ (lt_of_le_of_lt (pow_nonneg hδ L.card) ih')

private lemma multiset_exists_le_of_prod_le {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ L : Multiset ℝ, (∀ x ∈ L, 0 ≤ x) → L.prod ≤ δ ^ L.card →
      L ≠ 0 → ∃ x ∈ L, x ≤ δ := by
  intro L _ hprod hne
  by_contra hnone
  rw [not_exists] at hnone
  have hgt : ∀ x ∈ L, δ < x := fun x hx => lt_of_not_ge fun hle => hnone x ⟨hx, hle⟩
  have hstrict := multiset_prod_lt_pow hδ L hne hgt
  linarith

private lemma anti_product_lower_bound {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (P : MvPolynomial (Fin n) ℝ) (hdeg : P.totalDegree ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : ‖x₀‖ = 1) (hx₀_val : |MvPolynomial.eval (fun i => x₀ i) P| = 1) :
    ∃ x₁ : EuclideanSpace ℝ (Fin n), ‖x₁‖ = 1 ∧
      let δ := (1 : ℝ) / (8 * (d : ℝ) + 2)
      ((δ / 8) ^ (2 * d) * δ ^ (2 * d) / 10 ^ d) ≤
        |MvPolynomial.eval (fun i => x₁ i) P * MvPolynomial.eval (fun i => (-x₁) i) P| := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨b, hb0⟩ := exists_ortho_basis_with_first x₀ hx₀
  let y₀ := b ⟨1, by omega⟩
  have hy₀ : ‖y₀‖ = 1 := b.orthonormal.1 ⟨1, by omega⟩
  have hxy : inner ℝ x₀ y₀ = 0 := by
    rw [← hb0]
    exact b.orthonormal.2 (by simp [Fin.ext_iff])
  let Q := circleLift d P x₀ y₀
  have ⟨hQdeg_le, hQcoeff⟩ := circleLift_natDegree d P hdeg x₀ y₀
  have hQlead_ne : Q.coeff (2 * d) ≠ 0 := by
    rw [hQcoeff]
    intro h0
    rw [h0, abs_zero] at hx₀_val
    norm_num at hx₀_val
  have hQdeg : Q.natDegree = 2 * d :=
    le_antisymm hQdeg_le (Polynomial.le_natDegree_of_ne_zero hQlead_ne)
  let QC := Q.map Complex.ofRealHom
  have hQCdeg : QC.natDegree = 2 * d := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hQdeg]
  have hQC_lead : ‖QC.leadingCoeff‖ = 1 := by
    rw [Polynomial.leadingCoeff, hQCdeg]
    dsimp [QC]
    rw [Polynomial.coeff_map]
    change ‖Complex.ofReal (Q.coeff (2 * d))‖ = 1
    rw [Complex.norm_real, Real.norm_eq_abs, hQcoeff]
    exact hx₀_val
  have hsplits : QC.Splits := IsAlgClosed.splits QC
  have hcards : QC.roots.card = 2 * d := by
    rw [← hQCdeg]
    exact Polynomial.splits_iff_card_roots.mp hsplits
  let bad : Multiset ℂ := QC.roots + (QC.roots.filter (fun z => (1 : ℝ) / 4 < ‖z‖)).map (fun z => -z⁻¹)
  have hbad_card : bad.card ≤ 4 * d := by
    have hf : (QC.roots.filter (fun z => (1 : ℝ) / 4 < ‖z‖)).card ≤ QC.roots.card :=
      Multiset.card_le_card (Multiset.filter_le _ _)
    simp only [bad, Multiset.card_add, Multiset.card_map]
    omega
  let δ : ℝ := 1 / (8 * (d : ℝ) + 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp [δ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let u : Fin (4 * d + 1) → ℝ := fun k => 1 + (k : ℝ) / (4 * (d : ℝ))
  have hu_ge : ∀ k, 1 ≤ u k := fun k => by
    dsimp [u]
    have : 0 ≤ (k : ℝ) / (4 * (d : ℝ)) := by positivity
    linarith
  have hu_le : ∀ k, u k ≤ 2 := fun k => by
    dsimp [u]
    have hk : (k : ℝ) ≤ 4 * (d : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hd0 : (0 : ℝ) < 4 * (d : ℝ) := by positivity
    linarith [(div_le_one hd0).mpr hk]
  have hsep : ∀ k₁ k₂ : Fin (4 * d + 1), k₁ ≠ k₂ → 2 * δ < |u k₁ - u k₂| := by
    intro k₁ k₂ hne
    have hne' : (k₁ : ℕ) ≠ k₂ := fun h => hne (Fin.ext h)
    have hdiff : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
      rcases lt_or_gt_of_ne hne' with h | h
      · have : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]
        linarith
      · have : (k₂ : ℝ) + 1 ≤ k₁ := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hsub : |u k₁ - u k₂| = |(k₁ : ℝ) - (k₂ : ℝ)| / (4 * (d : ℝ)) := by
      dsimp [u]
      have : (1 + (k₁ : ℝ) / (4 * (d : ℝ))) - (1 + (k₂ : ℝ) / (4 * (d : ℝ))) =
          ((k₁ : ℝ) - (k₂ : ℝ)) / (4 * (d : ℝ)) := by ring
      rw [this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (d : ℝ))]
    rw [hsub]
    have hd0 : (0 : ℝ) < 4 * (d : ℝ) := by positivity
    have h1 : 1 / (4 * (d : ℝ)) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| / (4 * (d : ℝ)) :=
      div_le_div_of_nonneg_right hdiff hd0.le
    have h2 : 2 * δ < 1 / (4 * (d : ℝ)) := by
      dsimp [δ]
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  let hit (z : ℂ) : Finset (Fin (4 * d + 1)) := Finset.univ.filter fun k => |u k - z.re| < δ
  have hhit_le : ∀ z : ℂ, (hit z).card ≤ 1 := by
    intro z
    rw [Finset.card_le_one]
    intro k₁ hk₁ k₂ hk₂
    by_contra hne
    simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    have htr : |u k₁ - u k₂| ≤ |u k₁ - z.re| + |u k₂ - z.re| := by
      calc |u k₁ - u k₂| = |(u k₁ - z.re) - (u k₂ - z.re)| := by ring_nf
        _ ≤ |u k₁ - z.re| + |u k₂ - z.re| := abs_sub _ _
    linarith [hsep k₁ k₂ hne]
  let covered := bad.toFinset.biUnion hit
  have hcov_lt : covered.card < (Finset.univ : Finset (Fin (4 * d + 1))).card := by
    calc covered.card
        ≤ ∑ z ∈ bad.toFinset, (hit z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ bad.toFinset, 1 := Finset.sum_le_sum fun z _ => hhit_le z
      _ = bad.toFinset.card := by simp
      _ ≤ bad.card := Multiset.toFinset_card_le bad
      _ ≤ 4 * d := hbad_card
      _ < 4 * d + 1 := by omega
      _ = (Finset.univ : Finset (Fin (4 * d + 1))).card := by simp
  obtain ⟨k, _, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcov_lt
  have hfar : ∀ z ∈ bad, δ ≤ |u k - z.re| := by
    intro z hz
    by_contra hlt
    rw [not_le] at hlt
    apply hk_not
    refine Finset.mem_biUnion.mpr ⟨z, Multiset.mem_toFinset.mpr hz, ?_⟩
    simp [hit, hlt]
  let u₀ := u k
  have hu₀_ge : 1 ≤ u₀ := hu_ge k
  have hu₀_le : u₀ ≤ 2 := hu_le k
  let x₁ : EuclideanSpace ℝ (Fin n) := (u₀ ^ 2 + 1)⁻¹ • ((u₀ ^ 2 - 1) • x₀ + (2 * u₀) • y₀)
  have hx₁_norm : ‖x₁‖ = 1 := by
    have hpos : 0 < u₀ ^ 2 + 1 := by positivity
    have hsq1 : ‖x₁‖ ^ 2 = 1 := by
      dsimp [x₁]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_pow, inv_pow]
      have hsq : ‖(u₀ ^ 2 - 1) • x₀ + (2 * u₀) • y₀‖ ^ 2 = (u₀ ^ 2 + 1) ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, hx₀, hy₀, mul_one, mul_one,
          real_inner_smul_left, real_inner_smul_right, hxy, mul_zero, mul_zero]
        simp only [Real.norm_eq_abs, sq_abs]
        ring
      rw [hsq, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')]
    nlinarith [norm_nonneg x₁]
  have hQ_eq : QC = Polynomial.C QC.leadingCoeff *
      (QC.roots.map (fun z => Polynomial.X - Polynomial.C z)).prod :=
    Polynomial.Splits.eq_prod_roots hsplits
  have hQC_norm : ∀ t : ℂ, ‖QC.eval t‖ = (QC.roots.map (fun z => ‖t - z‖)).prod := by
    intro t
    conv_lhs => rw [hQ_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
      norm_mul, norm_multiset_prod_eq, hQC_lead, one_mul, Multiset.map_map]
  have hQC_real : ∀ r : ℝ, |Q.eval r| = ‖QC.eval (r : ℂ)‖ := by
    intro r
    have hmap : QC.eval (r : ℂ) = Complex.ofReal (Q.eval r) := by
      simpa [QC] using (Polynomial.eval_map_apply Complex.ofRealHom (p := Q) r)
    rw [hmap, Complex.norm_real, Real.norm_eq_abs]
  have hev1 : δ ^ (2 * d) ≤ |Q.eval u₀| := by
    have hcard1 : (QC.roots.map (fun z => ‖(u₀ : ℂ) - z‖)).card = 2 * d := by
      simpa using hcards
    rw [hQC_real u₀, hQC_norm, ← hcard1]
    refine multiset_prod_ge_pow hδ_pos.le _ fun r hr => ?_
    rw [Multiset.mem_map] at hr
    rcases hr with ⟨z, hz, rfl⟩
    have hdz := hfar z (Multiset.mem_add.mpr (Or.inl hz))
    have hre : |u₀ - z.re| ≤ ‖(u₀ : ℂ) - z‖ := by
      have := Complex.abs_re_le_norm ((u₀ : ℂ) - z)
      simpa using this
    linarith
  have hev2 : (δ / 8) ^ (2 * d) ≤ |Q.eval (-1 / u₀)| := by
    have hcard2 : (QC.roots.map (fun z => ‖((-1 / u₀ : ℝ) : ℂ) - z‖)).card = 2 * d := by
      simpa using hcards
    rw [hQC_real (-1 / u₀), hQC_norm, ← hcard2]
    refine multiset_prod_ge_pow (div_nonneg hδ_pos.le (by norm_num)) _ fun r hr => ?_
    rw [Multiset.mem_map] at hr
    rcases hr with ⟨z, hz, rfl⟩
    have hu₀_ne : (u₀ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : u₀ ≠ 0)
    have hfac : ((-1 / u₀ : ℝ) : ℂ) - z = -((u₀ : ℂ)⁻¹ * (1 + z * (u₀ : ℂ))) := by
      push_cast
      field_simp
      ring
    rw [hfac, norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hinv : (1 : ℝ) / 2 ≤ u₀⁻¹ := by
      rw [one_div]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hu₀_le
    have hlin : δ / 4 ≤ ‖1 + z * (u₀ : ℂ)‖ := by
      by_cases hz_small : ‖z‖ ≤ (1 : ℝ) / 4
      · have htri : 1 - ‖z * (u₀ : ℂ)‖ ≤ ‖1 + z * (u₀ : ℂ)‖ := by
          have := norm_sub_norm_le (1 : ℂ) (- (z * (u₀ : ℂ)))
          simpa using this
        have hzu : ‖z * (u₀ : ℂ)‖ ≤ 1 / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          nlinarith
        linarith [hδ_le_half]
      · rw [not_le] at hz_small
        have hz_ne : z ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hz_small
          norm_num at hz_small
        have hmem_bad : -z⁻¹ ∈ bad := by
          apply Multiset.mem_add.mpr
          right
          exact Multiset.mem_map.mpr ⟨z, Multiset.mem_filter.mpr ⟨hz, hz_small⟩, rfl⟩
        have hdz := hfar (-z⁻¹) hmem_bad
        have hre : |u₀ - (-z⁻¹).re| ≤ ‖(u₀ : ℂ) - (-z⁻¹)‖ := by
          have := Complex.abs_re_le_norm ((u₀ : ℂ) - (-z⁻¹))
          simpa using this
        have hid : 1 + z * (u₀ : ℂ) = z * ((u₀ : ℂ) - (-z⁻¹)) := by
          field_simp [hz_ne]
          ring
        rw [hid, norm_mul]
        nlinarith [le_trans hdz hre]
    nlinarith [hδ_pos]
  have hneg_x₁ : ((-1 / u₀) ^ 2 + 1)⁻¹ • (((-1 / u₀) ^ 2 - 1) • x₀ + (2 * (-1 / u₀)) • y₀) = -x₁ := by
    have hu₀_ne : u₀ ≠ 0 := by linarith
    have hpos1 : u₀ ^ 2 + 1 ≠ 0 := by positivity
    have hpos2 : (-1 / u₀) ^ 2 + 1 ≠ 0 := by positivity
    ext i
    simp only [x₁, PiLp.neg_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hu₀_ne, hpos1, hpos2]
    ring
  have hev_p1 : |Q.eval u₀| = (u₀ ^ 2 + 1) ^ d * |MvPolynomial.eval (fun i => x₁ i) P| := by
    rw [circleLift_eval d P hdeg x₀ y₀ u₀, abs_mul, abs_of_nonneg (by positivity)]
  have hev_p2 : |Q.eval (-1 / u₀)| = ((-1 / u₀) ^ 2 + 1) ^ d * |MvPolynomial.eval (fun i => (-x₁) i) P| := by
    rw [circleLift_eval d P hdeg x₀ y₀ (-1 / u₀), hneg_x₁, abs_mul, abs_of_nonneg (by positivity)]
  have hb1 : u₀ ^ 2 + 1 ≤ 5 := by nlinarith
  have hb2 : (-1 / u₀) ^ 2 + 1 ≤ 2 := by
    have h1 : (-1 / u₀) ^ 2 ≤ 1 := by
      have : -1 ≤ -1 / u₀ := by
        rw [neg_div, neg_le_neg_iff, div_le_one (by linarith)]
        exact hu₀_ge
      have : -1 / u₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
      nlinarith
    linarith
  have hmul : (u₀ ^ 2 + 1) ^ d * ((-1 / u₀) ^ 2 + 1) ^ d ≤ 10 ^ d := by
    calc (u₀ ^ 2 + 1) ^ d * ((-1 / u₀) ^ 2 + 1) ^ d
        ≤ 5 ^ d * 2 ^ d := mul_le_mul (pow_le_pow_left₀ (by positivity) hb1 d)
          (pow_le_pow_left₀ (by positivity) hb2 d) (by positivity) (by positivity)
      _ = 10 ^ d := by rw [← mul_pow]; norm_num
  refine ⟨x₁, hx₁_norm, ?_⟩
  rw [abs_mul]
  have hprod_eval : (u₀ ^ 2 + 1) ^ d * ((-1 / u₀) ^ 2 + 1) ^ d *
      (|MvPolynomial.eval (fun i => x₁ i) P| * |MvPolynomial.eval (fun i => (-x₁) i) P|) =
      |Q.eval u₀| * |Q.eval (-1 / u₀)| := by
    rw [hev_p1, hev_p2]; ring
  have h10_pos : (0 : ℝ) < 10 ^ d := by positivity
  rw [div_le_iff₀ h10_pos]
  calc (δ / 8) ^ (2 * d) * δ ^ (2 * d)
      ≤ |Q.eval (-1 / u₀)| * |Q.eval u₀| :=
        mul_le_mul hev2 hev1 (by positivity) (abs_nonneg _)
    _ = |Q.eval u₀| * |Q.eval (-1 / u₀)| := mul_comm _ _
    _ = (u₀ ^ 2 + 1) ^ d * ((-1 / u₀) ^ 2 + 1) ^ d *
          (|MvPolynomial.eval (fun i => x₁ i) P| * |MvPolynomial.eval (fun i => (-x₁) i) P|) :=
        hprod_eval.symm
    _ ≤ 10 ^ d * (|MvPolynomial.eval (fun i => x₁ i) P| * |MvPolynomial.eval (fun i => (-x₁) i) P|) :=
        mul_le_mul_of_nonneg_right hmul (by positivity)
    _ = (|MvPolynomial.eval (fun i => x₁ i) P| * |MvPolynomial.eval (fun i => (-x₁) i) P|) * 10 ^ d :=
        mul_comm _ _

private noncomputable def slicePoly {n : ℕ} (R : MvPolynomial (Fin n) ℝ)
    (x₁ w : EuclideanSpace ℝ (Fin n)) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.X * Polynomial.C (x₁ i) + Polynomial.C (w i)) R

private lemma slicePoly_eval {n : ℕ} (R : MvPolynomial (Fin n) ℝ)
    (x₁ w : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (slicePoly R x₁ w).eval t = MvPolynomial.eval (fun i => (t • x₁ + w) i) R := by
  unfold slicePoly
  rw [MvPolynomial.eval₂_eq', Polynomial.eval_finsetSum]
  conv_rhs => rw [R.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, MvPolynomial.eval_monomial, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]

private lemma natDegree_linear_pow (a b : ℝ) (k : ℕ) :
    ((Polynomial.X * Polynomial.C a + Polynomial.C b) ^ k).natDegree ≤ k ∧
    ((Polynomial.X * Polynomial.C a + Polynomial.C b) ^ k).coeff k = a ^ k := by
  have hp : (Polynomial.X * Polynomial.C a + Polynomial.C b).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp
  have h1 : ((Polynomial.X * Polynomial.C a + Polynomial.C b) ^ k).natDegree ≤ k := by
    simpa using le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left k hp)
  have hc : (Polynomial.X * Polynomial.C a + Polynomial.C b).coeff 1 = a := by simp
  have h2 : ((Polynomial.X * Polynomial.C a + Polynomial.C b) ^ k).coeff k = a ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have hk : ((Polynomial.X * Polynomial.C a + Polynomial.C b) ^ k).natDegree ≤ k := by
        simpa using le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left k hp)
      rw [coeff_mul_of_natDegree_le hk hp, ih hk, hc, pow_succ]
  exact ⟨h1, h2⟩

private lemma slicePoly_degree_and_coeff {n m : ℕ} (R : MvPolynomial (Fin n) ℝ)
    (hR : R.IsHomogeneous m) (x₁ w : EuclideanSpace ℝ (Fin n)) :
    (slicePoly R x₁ w).natDegree ≤ m ∧
      (slicePoly R x₁ w).coeff m = MvPolynomial.eval (fun i => x₁ i) R := by
  unfold slicePoly
  rw [MvPolynomial.eval₂_eq']
  have hterm : ∀ s ∈ R.support,
      (Polynomial.C (R.coeff s) * ∏ i : Fin n,
        (Polynomial.X * Polynomial.C (x₁ i) + Polynomial.C (w i)) ^ (s i)).natDegree ≤ m ∧
      (Polynomial.C (R.coeff s) * ∏ i : Fin n,
        (Polynomial.X * Polynomial.C (x₁ i) + Polynomial.C (w i)) ^ (s i)).coeff m =
        R.coeff s * ∏ i : Fin n, (x₁ i) ^ (s i) := by
    intro s hs
    have hdeg_s : s.sum (fun _ k => k) = m := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp hs) (hR.coeff_eq_zero hne)
    have hgen : ∀ (S : Finset (Fin n)),
        (∏ i ∈ S, (Polynomial.X * Polynomial.C (x₁ i) + Polynomial.C (w i)) ^ (s i)).natDegree ≤
          ∑ i ∈ S, s i ∧
        (∏ i ∈ S, (Polynomial.X * Polynomial.C (x₁ i) + Polynomial.C (w i)) ^ (s i)).coeff
          (∑ i ∈ S, s i) = ∏ i ∈ S, (x₁ i) ^ (s i) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
        have hfa := natDegree_linear_pow (x₁ a) (w a) (s a)
        refine ⟨le_trans Polynomial.natDegree_mul_le (by linarith [hfa.1, ih.1]), ?_⟩
        rw [coeff_mul_of_natDegree_le hfa.1 ih.1, hfa.2, ih.2]
    have hprod := hgen Finset.univ
    have hsum_eq : ∑ i : Fin n, s i = m := by
      rw [← hdeg_s]
      exact (Finsupp.sum_fintype s (fun _ k => k) (fun _ => rfl)).symm
    rw [hsum_eq] at hprod
    refine ⟨le_trans Polynomial.natDegree_mul_le ?_, ?_⟩
    · calc (Polynomial.C (R.coeff s)).natDegree +
              (∏ i : Fin n, (Polynomial.X * Polynomial.C (x₁ i) + Polynomial.C (w i)) ^ (s i)).natDegree
          ≤ 0 + m := add_le_add (by simp) hprod.1
        _ = m := zero_add m
    · rw [Polynomial.coeff_C_mul, hprod.2]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => (hterm s hs).1, ?_⟩
  rw [Polynomial.finsetSum_coeff]
  conv_rhs => rw [R.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [(hterm s hs).2, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp)]

private lemma measure_poly_sublevel_le {m : ℕ} (hm : 1 ≤ m) (p : Polynomial ℝ)
    (hpdeg : p.natDegree = m) {α : ℝ} (hα : 0 < α) (hlead : α ≤ |p.leadingCoeff|)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (volume : Measure ℝ) {t : ℝ | |p.eval t| ≤ ε} ≤
      ENNReal.ofReal (2 * (m : ℝ) * (ε / α) ^ (1 / (m : ℝ))) := by
  let pC := p.map Complex.ofRealHom
  have hpCdeg : pC.natDegree = m := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hpdeg]
  have hsplits : pC.Splits := IsAlgClosed.splits pC
  have hcards : pC.roots.card = m := by
    rw [← hpCdeg]
    exact Polynomial.splits_iff_card_roots.mp hsplits
  have hpC_eq : pC = Polynomial.C pC.leadingCoeff *
      (pC.roots.map (fun z => Polynomial.X - Polynomial.C z)).prod :=
    Polynomial.Splits.eq_prod_roots hsplits
  have hpC_lead : α ≤ ‖pC.leadingCoeff‖ := by
    simpa [pC, Polynomial.leadingCoeff, hpCdeg, hpdeg, Complex.norm_real] using hlead
  let δ := (ε / α) ^ (1 / (m : ℝ))
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hpow_m : δ ^ m = ε / α := by
    dsimp [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hm_ne,
      Real.rpow_one]
  have hsub : {t : ℝ | |p.eval t| ≤ ε} ⊆
      ⋃ z ∈ pC.roots.toFinset, Metric.closedBall z.re δ := by
    intro t ht
    rw [Set.mem_setOf_eq] at ht
    have hprod_le : (pC.roots.map (fun z => ‖(t : ℂ) - z‖)).prod ≤ δ ^ m := by
      have hnorm : |p.eval t| = ‖pC.leadingCoeff‖ *
          (pC.roots.map (fun z => ‖(t : ℂ) - z‖)).prod := by
        have h1 : |p.eval t| = ‖pC.eval (t : ℂ)‖ := by
          have hmap : pC.eval (t : ℂ) = Complex.ofReal (p.eval t) := by
            simpa [pC] using (Polynomial.eval_map_apply Complex.ofRealHom (p := p) t)
          rw [hmap, Complex.norm_real, Real.norm_eq_abs]
        rw [h1]
        conv_lhs => rw [hpC_eq]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
          Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
          norm_mul, norm_multiset_prod_eq, Multiset.map_map]
      rw [hpow_m, le_div_iff₀ hα]
      calc (pC.roots.map (fun z => ‖(t : ℂ) - z‖)).prod * α
          ≤ (pC.roots.map (fun z => ‖(t : ℂ) - z‖)).prod * ‖pC.leadingCoeff‖ :=
            mul_le_mul_of_nonneg_left hpC_lead (Multiset.prod_nonneg fun x hx => by
              rw [Multiset.mem_map] at hx; rcases hx with ⟨z, _, rfl⟩; exact norm_nonneg _)
        _ = |p.eval t| := by rw [hnorm, mul_comm]
        _ ≤ ε := ht
    have hne_roots : (pC.roots.map (fun z => ‖(t : ℂ) - z‖)) ≠ 0 := by
      intro h0
      have := congr_arg Multiset.card h0
      simp [hcards] at this
      omega
    have hcard_map : (pC.roots.map (fun z => ‖(t : ℂ) - z‖)).card = m := by
      simpa using hcards
    rw [← hcard_map] at hprod_le
    obtain ⟨r, hr_mem, hr_le⟩ := multiset_exists_le_of_prod_le hδ_nonneg _ (fun x hx => by
      rw [Multiset.mem_map] at hx; rcases hx with ⟨z, _, rfl⟩; exact norm_nonneg _) hprod_le hne_roots
    rw [Multiset.mem_map] at hr_mem
    rcases hr_mem with ⟨z, hz, rfl⟩
    refine Set.mem_biUnion (Multiset.mem_toFinset.mpr hz) ?_
    rw [Metric.mem_closedBall, Real.dist_eq]
    have hre : |t - z.re| ≤ ‖(t : ℂ) - z‖ := by
      have := Complex.abs_re_le_norm ((t : ℂ) - z)
      simpa using this
    exact le_trans hre hr_le
  calc (volume : Measure ℝ) {t : ℝ | |p.eval t| ≤ ε}
      ≤ (volume : Measure ℝ) (⋃ z ∈ pC.roots.toFinset, Metric.closedBall z.re δ) :=
        measure_mono hsub
    _ ≤ ∑ z ∈ pC.roots.toFinset, (volume : Measure ℝ) (Metric.closedBall z.re δ) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _z ∈ pC.roots.toFinset, ENNReal.ofReal (2 * δ) := by
        simp [Real.volume_closedBall]
    _ = (pC.roots.toFinset.card : ENNReal) * ENNReal.ofReal (2 * δ) := by simp
    _ ≤ (m : ENNReal) * ENNReal.ofReal (2 * δ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast le_trans (Multiset.toFinset_card_le pC.roots) (le_of_eq hcards)
    _ = ENNReal.ofReal (2 * (m : ℝ) * δ) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        ring_nf

private lemma volume_homog_ball_le_succ {k m : ℕ} (hm : 1 ≤ m)
    (R : MvPolynomial (Fin (k + 1)) ℝ) (hR : R.IsHomogeneous m)
    (x₁ : EuclideanSpace ℝ (Fin (k + 1))) (hx₁ : ‖x₁‖ = 1)
    {α : ℝ} (hα : 0 < α) (hval : α ≤ |MvPolynomial.eval (fun i => x₁ i) R|)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (volume : Measure (EuclideanSpace ℝ (Fin (k + 1))))
      {y : EuclideanSpace ℝ (Fin (k + 1)) | y ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ∧
        |MvPolynomial.eval (fun i => y i) R| ≤ ε} ≤
      ENNReal.ofReal (2 ^ k * 2 * (m : ℝ) * (ε / α) ^ (1 / (m : ℝ))) := by
  let E := EuclideanSpace ℝ (Fin (k + 1))
  obtain ⟨b, hb0⟩ := exists_ortho_basis_with_first x₁ hx₁
  let T : E ≃ₗᵢ[ℝ] E := b.repr.symm
  have hTe0 : T (PiLp.single 2 (0 : Fin (k + 1)) (1 : ℝ)) = x₁ := by
    dsimp [T]
    have hs : PiLp.single 2 (0 : Fin (k + 1)) (1 : ℝ) = EuclideanSpace.single 0 1 := rfl
    rw [hs, ← hb0, ← b.repr_self 0, b.repr.symm_apply_apply]
  let e1 : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  let Φ : ℝ × (Fin k → ℝ) → E := fun p => T (WithLp.toLp 2 (e1.symm p))
  have hmp_e1 : MeasurePreserving e1.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
  have hmp_lp : MeasurePreserving (WithLp.toLp 2 : (Fin (k + 1) → ℝ) → E) volume volume :=
    PiLp.volume_preserving_toLp (Fin (k + 1))
  have hmp_T : MeasurePreserving T volume volume := T.measurePreserving
  have hmp_Φ : MeasurePreserving Φ (volume.prod volume) volume :=
    hmp_T.comp (hmp_lp.comp hmp_e1)
  let S_ball : Set E := {y : E | y ∈ ball (0 : E) 1 ∧ |MvPolynomial.eval (fun i => y i) R| ≤ ε}
  have hS_meas : MeasurableSet S_ball := by
    refine isOpen_ball.measurableSet.inter ?_
    exact (eval_continuous R).abs.measurable measurableSet_Iic
  have hpre_meas : MeasurableSet (Φ ⁻¹' S_ball) := hS_meas.preimage hmp_Φ.measurable
  rw [← hmp_Φ.measure_preimage hS_meas.nullMeasurableSet]
  rw [Measure.prod_apply_symm hpre_meas]
  let box : Set (Fin k → ℝ) := Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
  have hslice : ∀ y' : Fin k → ℝ,
      (volume : Measure ℝ) {t : ℝ | (t, y') ∈ Φ ⁻¹' S_ball} ≤
        box.indicator (fun _ => ENNReal.ofReal (2 * (m : ℝ) * (ε / α) ^ (1 / (m : ℝ)))) y' := by
    intro y'
    by_cases hy' : y' ∈ box
    · rw [Set.indicator_of_mem hy']
      let w : E := T (WithLp.toLp 2 (Fin.insertNth 0 0 y'))
      have hΦ_eq : ∀ t : ℝ, Φ (t, y') = t • x₁ + w := by
        intro t
        have hfun : e1.symm (t, y') = t • Pi.single 0 1 + Fin.insertNth 0 0 y' := by
          rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
          ext j
          refine Fin.cases ?_ (fun j' => ?_) j <;> simp [Pi.single_apply]
        have hlp : WithLp.toLp 2 (e1.symm (t, y')) =
            t • PiLp.single 2 (0 : Fin (k + 1)) (1 : ℝ) +
              WithLp.toLp 2 (Fin.insertNth 0 0 y') := by
          rw [hfun]
          ext j
          simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.single_apply]
        dsimp [Φ, w]
        rw [hlp, map_add, map_smul, hTe0]
      let p := slicePoly R x₁ w
      have ⟨hpdeg_le, hpcoeff⟩ := slicePoly_degree_and_coeff R hR x₁ w
      have hp_lead_ne : p.coeff m ≠ 0 := by
        rw [hpcoeff]
        intro h0
        rw [h0, abs_zero] at hval
        linarith
      have hpdeg : p.natDegree = m :=
        le_antisymm hpdeg_le (Polynomial.le_natDegree_of_ne_zero hp_lead_ne)
      have hlead : α ≤ |p.leadingCoeff| := by
        rw [Polynomial.leadingCoeff, hpdeg, hpcoeff]
        exact hval
      have hsub_t : {t : ℝ | (t, y') ∈ Φ ⁻¹' S_ball} ⊆ {t : ℝ | |p.eval t| ≤ ε} := by
        intro t ht
        simp only [Set.mem_preimage, Set.mem_setOf_eq, S_ball] at ht
        rw [Set.mem_setOf_eq, slicePoly_eval, ← hΦ_eq t]
        exact ht.2
      exact le_trans (measure_mono hsub_t) (measure_poly_sublevel_le hm p hpdeg hα hlead hε)
    · rw [Set.indicator_of_notMem hy']
      have hempty : {t : ℝ | (t, y') ∈ Φ ⁻¹' S_ball} = ∅ := by
        ext t
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro ht
        apply hy'
        simp only [box, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
        intro j
        have hnorm_lt : ‖WithLp.toLp 2 (e1.symm (t, y'))‖ < 1 := by
          have := ht.1
          rw [mem_ball_zero_iff] at this
          simpa [Φ, T.norm_map] using this
        have hcoord := PiLp.norm_apply_le (WithLp.toLp 2 (e1.symm (t, y'))) j.succ
        have heq : (WithLp.toLp 2 (e1.symm (t, y'))).ofLp j.succ = y' j := by
          change (e1.symm (t, y')) j.succ = y' j
          rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
          simp
        rw [heq, Real.norm_eq_abs] at hcoord
        have hle1 : |y' j| ≤ 1 := le_trans hcoord hnorm_lt.le
        exact abs_le.mp hle1
      rw [hempty, measure_empty]
  have hbox_meas : MeasurableSet box :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hbox_vol : (volume : Measure (Fin k → ℝ)) box = ENNReal.ofReal (2 ^ k) := by
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add]
    norm_num
  calc ∫⁻ y', (volume : Measure ℝ) {t : ℝ | (t, y') ∈ Φ ⁻¹' S_ball} ∂volume
      ≤ ∫⁻ y', box.indicator (fun _ => ENNReal.ofReal (2 * (m : ℝ) * (ε / α) ^ (1 / (m : ℝ)))) y' ∂volume :=
        lintegral_mono hslice
    _ = ENNReal.ofReal (2 * (m : ℝ) * (ε / α) ^ (1 / (m : ℝ))) * (volume : Measure (Fin k → ℝ)) box := by
        rw [lintegral_indicator hbox_meas, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
          Set.univ_inter, mul_comm]
    _ = ENNReal.ofReal (2 ^ k * 2 * (m : ℝ) * (ε / α) ^ (1 / (m : ℝ))) := by
        rw [hbox_vol, ← ENNReal.ofReal_mul (by positivity)]
        ring_nf

private lemma volume_homog_ball_le {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (R : MvPolynomial (Fin n) ℝ) (hR : R.IsHomogeneous m)
    (x₁ : EuclideanSpace ℝ (Fin n)) (hx₁ : ‖x₁‖ = 1)
    {α : ℝ} (hα : 0 < α) (hval : α ≤ |MvPolynomial.eval (fun i => x₁ i) R|)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
      {y : EuclideanSpace ℝ (Fin n) | y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
        |MvPolynomial.eval (fun i => y i) R| ≤ ε} ≤
      ENNReal.ofReal (2 ^ (n - 1) * 2 * (m : ℝ) * (ε / α) ^ (1 / (m : ℝ))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  simpa using volume_homog_ball_le_succ hm R hR x₁ hx₁ hα hval hε

theorem main_proof :
    ∀ n d : ℕ, 2 ≤ n → ∃ c : ℝ, 0 < c ∧ ∃ c' : ℝ,
      ∀ P : MvPolynomial (Fin n) ℝ, P.totalDegree = d →
        variance (evalS P) (unifSphere n) = 1 →
        ∀ ε : ℝ, 0 ≤ ε →
          ((unifSphere n) {x | |evalS P x| ≤ ε}).toReal ≤ c' * ε ^ c := by
  intro n d hn
  let E := EuclideanSpace ℝ (Fin n)
  let m := 4 * d + 2
  have hm : 1 ≤ m := by omega
  let c : ℝ := 1 / (m : ℝ)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, ?_⟩
  by_cases hd0 : d = 0
  · refine ⟨1, fun P hdeg hvar => ?_⟩
    exfalso
    exact totalDegree_ne_zero_of_variance_eq_one hn P hvar (hdeg.trans hd0)
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
  let δ : ℝ := 1 / (8 * (d : ℝ) + 2)
  let α : ℝ := (δ / 8) ^ (2 * d) * δ ^ (2 * d) / 10 ^ d
  have hα_pos : 0 < α := by positivity
  let V_ball : ℝ := ((volume : Measure E) (ball (0 : E) 1)).toReal
  have hpos_ball : 0 < (volume : Measure E) (ball (0 : E) 1) :=
    isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩
  have hlt_ball : (volume : Measure E) (ball (0 : E) 1) < ⊤ := measure_ball_lt_top
  have hV_pos : 0 < V_ball := ENNReal.toReal_pos hpos_ball.ne' hlt_ball.ne
  let c' : ℝ := (2 ^ (n - 1) * 2 * (m : ℝ) / α ^ c) / V_ball
  refine ⟨c', fun P hdeg hvar ε hε => ?_⟩
  obtain ⟨x_max, hx_max⟩ := exists_max_on_sphere hn P
  obtain ⟨x_ge, hx_ge⟩ := exists_ge_one_of_variance_eq_one hn P hvar
  let M : ℝ := |evalS P x_max|
  have hM_ge1 : 1 ≤ M := le_trans hx_ge (hx_max x_ge)
  have hM_pos : 0 < M := by linarith
  let P_norm : MvPolynomial (Fin n) ℝ := MvPolynomial.C (M⁻¹) * P
  have hP_norm_deg : P_norm.totalDegree ≤ d := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp [hdeg]
  have hP_norm_max : |MvPolynomial.eval (fun i => (x_max : E) i) P_norm| = 1 := by
    simp only [P_norm, map_mul, MvPolynomial.eval_C, abs_mul, abs_inv]
    dsimp [M]
    rw [abs_abs]
    change (|evalS P x_max|)⁻¹ * |evalS P x_max| = 1
    exact inv_mul_cancel₀ hM_pos.ne'
  have hP_norm_le1 : ∀ x : E, ‖x‖ = 1 → |MvPolynomial.eval (fun i => x i) P_norm| ≤ 1 := by
    intro x hx
    let xs : sphere (0 : E) 1 := ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
    have hxs := hx_max xs
    simp only [P_norm, map_mul, MvPolynomial.eval_C, abs_mul, abs_inv]
    rw [abs_of_pos hM_pos]
    change M⁻¹ * |evalS P xs| ≤ 1
    rw [inv_mul_le_one₀ hM_pos]
    exact hxs
  obtain ⟨x₁, hx₁_norm, hx₁_lb⟩ :=
    anti_product_lower_bound hn hd1 P_norm hP_norm_deg (x_max : E)
      (mem_sphere_zero_iff_norm.mp x_max.2) hP_norm_max
  let R := N2 n * (homogEven d P_norm) ^ 2 - (homogOdd d P_norm) ^ 2
  have hR_homog : R.IsHomogeneous m := isHomogeneous_R d P_norm hP_norm_deg
  have hR_lb : α ≤ |MvPolynomial.eval (fun i => x₁ i) R| := by
    rw [eval_anti_product d P_norm hP_norm_deg x₁ hx₁_norm]
    exact hx₁_lb
  let A : Set (sphere (0 : E) 1) := {x | |evalS P x| ≤ ε}
  have hA_meas : MeasurableSet A :=
    (evalS_continuous P).abs.measurable measurableSet_Iic
  have hcone_sub : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A) ⊆
      {y : E | y ∈ ball (0 : E) 1 ∧ |MvPolynomial.eval (fun i => y i) R| ≤ ε} := by
    rintro y ⟨r, hr, x, ⟨x', hx', rfl⟩, rfl⟩
    rcases hr with ⟨hr0, hr1⟩
    have hx'_norm : ‖(x' : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x'.2
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, hx'_norm, mul_one]
      exact hr1
    · have hsmul : MvPolynomial.eval (fun i => (r • (x' : E)) i) R =
          r ^ m * MvPolynomial.eval (fun i => (x' : E) i) R := by
        have : (fun i => (r • (x' : E)) i) = fun i => r * (x' : E) i := by
          ext i; rfl
        rw [this]
        exact eval_smul_homog R hR_homog r _
      rw [hsmul, abs_mul, abs_of_nonneg (pow_nonneg hr0.le m)]
      rw [eval_anti_product d P_norm hP_norm_deg (x' : E) hx'_norm, abs_mul]
      have h1 : r ^ m ≤ 1 := pow_le_one₀ hr0.le hr1.le
      have h2 : |MvPolynomial.eval (fun i => (x' : E) i) P_norm| ≤ ε := by
        simp only [P_norm, map_mul, MvPolynomial.eval_C, abs_mul, abs_inv, abs_of_pos hM_pos]
        change M⁻¹ * |evalS P x'| ≤ ε
        have hx'ε : |evalS P x'| ≤ ε := hx'
        calc M⁻¹ * |evalS P x'| ≤ 1 * |evalS P x'| :=
              mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hM_ge1) (abs_nonneg _)
          _ = |evalS P x'| := one_mul _
          _ ≤ ε := hx'ε
      have h3 : |MvPolynomial.eval (fun i => (-(x' : E)) i) P_norm| ≤ 1 :=
        hP_norm_le1 (-(x' : E)) (by simpa using hx'_norm)
      calc r ^ m * (|MvPolynomial.eval (fun i => (x' : E) i) P_norm| *
              |MvPolynomial.eval (fun i => (-(x' : E)) i) P_norm|)
          ≤ 1 * (ε * 1) := mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity))
            (by positivity) zero_le_one
        _ = ε := by ring
  have hvol_bound := le_trans (measure_mono hcone_sub)
    (volume_homog_ball_le hn hm R hR_homog x₁ hx₁_norm hα_pos hR_lb hε)
  have hfin : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  have hsph : (unifSphere n) A =
      ((volume : Measure E) (ball (0 : E) 1))⁻¹ *
        (volume : Measure E) (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A)) := by
    simp only [unifSphere, Measure.smul_apply, smul_eq_mul, Measure.toSphere_apply_univ,
      Measure.toSphere_apply' _ hA_meas, finrank_euclideanSpace_fin]
    rw [hfin]
    have hn0 : (n : ENNReal) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn_top : (n : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top n
    rw [ENNReal.mul_inv (Or.inl hn0) (Or.inl hn_top), mul_comm (n : ENNReal)⁻¹, mul_assoc,
      ← mul_assoc (n : ENNReal)⁻¹, ENNReal.inv_mul_cancel hn0 hn_top, one_mul]
  rw [hsph, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change V_ball⁻¹ * ((volume : Measure E) (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A))).toReal ≤ c' * ε ^ c
  have htoReal : ((volume : Measure E) (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A))).toReal ≤
      2 ^ (n - 1) * 2 * (m : ℝ) * (ε / α) ^ c := by
    calc ((volume : Measure E) (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A))).toReal
        ≤ (ENNReal.ofReal (2 ^ (n - 1) * 2 * (m : ℝ) * (ε / α) ^ c)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_bound
      _ = 2 ^ (n - 1) * 2 * (m : ℝ) * (ε / α) ^ c :=
          ENNReal.toReal_ofReal (by positivity)
  have hrpow : (ε / α) ^ c = ε ^ c / α ^ c := Real.div_rpow hε hα_pos.le c
  calc V_ball⁻¹ * ((volume : Measure E) (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A))).toReal
      ≤ V_ball⁻¹ * (2 ^ (n - 1) * 2 * (m : ℝ) * (ε / α) ^ c) :=
        mul_le_mul_of_nonneg_left htoReal (by positivity)
    _ = c' * ε ^ c := by
        dsimp [c']
        rw [hrpow]
        ring

end MO467022Proof

theorem OMA.solution : type_of% @OMA.S_mo_467022.main :=
  MO467022Proof.main_proof
