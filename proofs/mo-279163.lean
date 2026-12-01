import OMAStatements.S_mo_279163

/-!
# A total subspace of the dual whose gauge does not dominate the norm

Mikhail Ostrovskii gave a negative answer using a sum of copies of ℓ¹
(https://mathoverflow.net/a/279289). We use an explicit sup-norm example.

For a bounded sequence `r` and a null family `t` on pairs of natural numbers,
observe `r n / (n + 1) + t (n, j)`. Each row limit recovers its first term.
Finite sets of observations can be interpolated by null families of the same
sup norm. This compares the gauge of the span of the observations with their
sup norm. On the unit ball, uniform convergence preserves the bound on the
recovered coordinates. Unit vectors supported on the nth root coordinate
have gauge at most `1 / (n + 1)`.
-/

open Filter
open scoped Topology BoundedContinuousFunction ZeroAtInfty

noncomputable section
namespace GaugeExample

abbrev Roots := BoundedContinuousFunction ℕ ℝ
abbrev Tails := ZeroAtInftyContinuousMap (ℕ × ℕ) ℝ
abbrev F := Roots × Tails
abbrev Y := BoundedContinuousFunction (ℕ × ℕ) ℝ

def weight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
def obs (x : F) (n j : ℕ) : ℝ := weight n * x.1 n + x.2 (n,j)

lemma weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity
lemma weight_le (n : ℕ) : weight n ≤ 1 := by
  unfold weight
  apply (div_le_iff₀ (by positivity)).2
  simp

private lemma obs_bound (x : F) (n j : ℕ) : ‖obs x n j‖ ≤ 2*‖x‖ := by
  have h₁ := x.1.norm_coe_le_norm n
  have h₂ : ‖x.2 (n,j)‖ ≤ ‖x.2‖ := x.2.toBCF.norm_coe_le_norm (n,j)
  calc
    ‖obs x n j‖ ≤ ‖weight n * x.1 n‖ + ‖x.2 (n,j)‖ := norm_add_le .. 
    _ ≤ ‖x.1 n‖ + ‖x.2 (n,j)‖ := by
      rw [norm_mul, Real.norm_eq_abs (weight n), abs_of_pos (weight_pos n)]
      linarith only [mul_le_of_le_one_left (norm_nonneg (x.1 n)) (weight_le n)]
    _ ≤ 2 * ‖x‖ := by linarith [norm_fst_le x, norm_snd_le x]

def valCLM (n j : ℕ) : F →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x : F => obs x n j
      map_add' := by
        intro x y
        change weight n * (x.1 n + y.1 n) + (x.2 (n,j) + y.2 (n,j)) = _
        simp only [obs]; ring
      map_smul' := by
        intro c x
        change weight n * (c * x.1 n) + c * x.2 (n,j) = c * _
        simp only [obs]; ring } 2 (fun x => obs_bound x n j)

lemma valCLM_apply (n j : ℕ) (x : F) : valCLM n j x = obs x n j := rfl

def E : Submodule ℝ (F →L[ℝ] ℝ) :=
  Submodule.span ℝ (Set.range (fun ij : ℕ × ℕ => valCLM ij.1 ij.2))

def embed (x : F) : Y :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun i : ℕ × ℕ => obs x i.1 i.2)
    (2 * ‖x‖) (fun i => obs_bound x i.1 i.2)

lemma embed_apply (x : F) (i : ℕ × ℕ) : embed x i = obs x i.1 i.2 := rfl

lemma embed_sub (x y : F) : embed (x-y) = embed x - embed y := by
  ext i
  exact (valCLM i.1 i.2).map_sub x y

lemma row_limit (x : F) (n : ℕ) :
    Tendsto (fun j => obs x n j) atTop (𝓝 (weight n * x.1 n)) := by
  have ht : Tendsto (fun j : ℕ => (n,j)) atTop (cocompact (ℕ × ℕ)) := by
    rw [cocompact_eq_cofinite, ← Nat.cofinite_eq_atTop]
    apply Function.Injective.tendsto_cofinite
    intro i j hij
    exact congrArg Prod.snd hij
  have hz := (zero_at_infty x.2).comp ht
  simpa only [obs, add_zero, Function.comp_def] using
    (tendsto_const_nhds (x := weight n * x.1 n)).add hz

lemma weight_mul_root_bound (x : F) (n : ℕ) :
    |weight n * x.1 n| ≤ ‖embed x‖ :=
  le_of_tendsto (row_limit x n).abs (Eventually.of_forall fun j =>
    (embed x).norm_coe_le_norm (n,j))

lemma valCLM_bound (n j : ℕ) : ‖valCLM n j‖ ≤ 2 :=
  (valCLM n j).opNorm_le_bound (by norm_num) (fun x => obs_bound x n j)

private lemma determined_by_finitely_many {e : F →L[ℝ] ℝ} (he : e ∈ E) :
    ∃ s : Finset (ℕ × ℕ), ∀ x y : F,
      (∀ i ∈ s, embed x i = embed y i) → e x = e y := by
  classical
  change e ∈ Submodule.span ℝ _ at he
  induction he using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    refine ⟨{i}, fun x y h => ?_⟩
    simpa only [embed_apply, valCLM_apply] using h i (Finset.mem_singleton_self i)
  | zero => exact ⟨∅, fun x y h => rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    refine ⟨s ∪ t, fun x y h => ?_⟩
    exact congrArg₂ (· + ·)
      (hs x y fun i hi => h i (Finset.mem_union_left _ hi))
      (ht x y fun i hi => h i (Finset.mem_union_right _ hi))
  | smul a z _ hz =>
    obtain ⟨s, hs⟩ := hz
    exact ⟨s, fun x y h => congrArg (a • ·) (hs x y h)⟩

private def truncateTail (s : Finset (ℕ × ℕ)) (f : Y) : Tails where
  toFun i := if i ∈ s then f i else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite]
    apply tendsto_const_nhds.congr'
    filter_upwards [s.finite_toSet.compl_mem_cofinite] with i hi
    simp [show i ∉ s from hi]

private lemma truncateTail_norm (s : Finset (ℕ × ℕ)) (f : Y) :
    ‖truncateTail s f‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).2
  intro i
  change ‖if i ∈ s then f i else 0‖ ≤ ‖f‖
  split
  · exact f.norm_coe_le_norm i
  · simp

lemma upper (x : F) : OMA.S_mo_279163.gauge E x ≤ ‖embed x‖ := by
  classical
  apply Real.sSup_le _ (norm_nonneg _)
  rintro _ ⟨e, he, hne, rfl⟩
  obtain ⟨s, hs⟩ := determined_by_finitely_many he
  let y : F := (0, truncateTail s (embed x))
  have hxy : e x = e y := by
    apply hs
    intro i hi
    rw [embed_apply y, obs]
    change embed x i = weight i.1 * 0 + (if (i.1,i.2) ∈ s then embed x (i.1,i.2) else 0)
    simp [hi]
  have hy : ‖y‖ ≤ ‖embed x‖ := by
    change max ‖(0 : Roots)‖ ‖truncateTail s (embed x)‖ ≤ _
    exact max_le (by simp) (truncateTail_norm s (embed x))
  rw [hxy, div_le_iff₀ (norm_pos_iff.mpr hne), mul_comm]
  exact (e.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg e))

lemma lower (x : F) : ‖embed x‖ ≤ 2 * OMA.S_mo_279163.gauge E x := by
  let S : Set ℝ := {t | ∃ e : F →L[ℝ] ℝ, e ∈ E ∧ e ≠ 0 ∧ t = ‖e x‖ / ‖e‖}
  have hs : BddAbove S := by
    refine ⟨‖x‖, ?_⟩
    rintro _ ⟨e, _, he, rfl⟩
    change ‖e x‖ / ‖e‖ ≤ ‖x‖
    have hnorm : 0 < ‖e‖ := lt_of_le_of_ne e.opNorm_nonneg (fun h => he ((ContinuousLinearMap.opNorm_zero_iff e).mp h.symm))
    exact (div_le_iff₀ hnorm).2 ((e.le_opNorm x).trans_eq (mul_comm _ _))
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro ij
  let e := valCLM ij.1 ij.2
  have he : e ≠ 0 := by
    intro h
    have hpos : 0 < e ((1 : Roots), (0 : Tails)) := by
      change 0 < valCLM ij.1 ij.2 ((1 : Roots), (0 : Tails))
      simpa [valCLM_apply, obs] using weight_pos ij.1
    rw [h] at hpos
    simp at hpos
  have henorm : 0 < ‖e‖ := lt_of_le_of_ne e.opNorm_nonneg (fun h => he ((ContinuousLinearMap.opNorm_zero_iff e).mp h.symm))
  have hm : e ∈ E := Submodule.subset_span ⟨ij, rfl⟩
  have hratio : ‖e x‖ / ‖e‖ ≤ OMA.S_mo_279163.gauge E x :=
    le_csSup hs (show ‖e x‖ / ‖e‖ ∈ S from ⟨e, hm, he, rfl⟩)
  have hnonneg := (div_nonneg (norm_nonneg (e x)) (norm_nonneg e)).trans hratio
  rw [embed_apply, ← valCLM_apply]
  calc
    ‖e x‖ ≤ OMA.S_mo_279163.gauge E x * ‖e‖ :=
      (div_le_iff₀ henorm).1 hratio
    _ ≤ OMA.S_mo_279163.gauge E x * 2 :=
      mul_le_mul_of_nonneg_left (valCLM_bound _ _) hnonneg
    _ = 2 * OMA.S_mo_279163.gauge E x := mul_comm _ _

private lemma tail_bound (x : F) : ‖x.2‖ ≤ 2 * ‖embed x‖ := by
  change ‖x.2.toBCF‖ ≤ _
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro p
  have h := (embed x).norm_coe_le_norm p
  rw [Real.norm_eq_abs, embed_apply] at h
  have hr := weight_mul_root_bound x p.1
  change |x.2 p| ≤ _
  calc
    |x.2 p| = |obs x p.1 p.2 - weight p.1 * x.1 p.1| := by simp [obs]
    _ ≤ |obs x p.1 p.2| + |weight p.1 * x.1 p.1| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sub_le (obs x p.1 p.2) (weight p.1 * x.1 p.1))
    _ ≤ 2 * ‖embed x‖ := by linarith

lemma recover (u : ℕ → F) (hu : ∀ m, ‖u m‖ ≤ 1) (hc : CauchySeq (fun m => embed (u m))) :
    ∃ x : F, ‖x‖ ≤ 1 ∧ Tendsto (fun m => embed (u m)) atTop (𝓝 (embed x)) := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  have htc : CauchySeq (fun m => (u m).2) := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hc (ε / 2) (half_pos hε)
    refine ⟨N, fun i hi j hj => ?_⟩
    have h := tail_bound (u i - u j)
    rw [embed_sub] at h
    have hij := hN i hi j hj
    rw [dist_eq_norm] at hij ⊢
    change ‖(u i).2 - (u j).2‖ ≤ 2 * ‖embed (u i) - embed (u j)‖ at h
    linarith
  obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete htc
  have hy' (p : ℕ × ℕ) : Tendsto (fun m => embed (u m) p) atTop (𝓝 (y p)) :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hy).tendsto_at p
  have ht' (p : ℕ × ℕ) : Tendsto (fun m => (u m).2 p) atTop (𝓝 (t p)) :=
    (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.1 ht).tendsto_at p
  let r (n : ℕ) := (y (n, 0) - t (n, 0)) / weight n
  have hr (n : ℕ) : Tendsto (fun m => (u m).1 n) atTop (𝓝 (r n)) := by
    have h := ((hy' (n, 0)).sub (ht' (n, 0))).div_const (weight n)
    simpa [r, embed_apply, obs, (weight_pos n).ne'] using h
  have hrb (n : ℕ) : ‖r n‖ ≤ 1 := by
    apply le_of_tendsto (hr n).norm
    exact Eventually.of_forall fun m =>
      ((u m).1.norm_coe_le_norm n).trans ((norm_fst_le (u m)).trans (hu m))
  let a : Roots := BoundedContinuousFunction.mkOfDiscrete r 2 (by
    intro n k
    calc
      dist (r n) (r k) ≤ ‖r n‖ + ‖r k‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 := by linarith [hrb n, hrb k])
  refine ⟨(a, t), ?_, ?_⟩
  · rw [Prod.norm_mk, max_le_iff]
    exact ⟨(BoundedContinuousFunction.norm_le (by norm_num : (0:ℝ) ≤ 1)).2 hrb,
      le_of_tendsto ht.norm (Eventually.of_forall fun m => (norm_snd_le (u m)).trans (hu m))⟩
  · suffices eq : y = embed (a, t) by rwa [← eq]
    apply BoundedContinuousFunction.ext
    intro p
    have h := ((hr p.1).const_mul (weight p.1)).add (ht' p)
    apply tendsto_nhds_unique (hy' p)
    simpa [embed_apply, obs, a] using h

/-- The observations separate points: each root is recovered as a row limit. -/
lemma separates : ∀ x : F, (∀ e : F →L[ℝ] ℝ, e ∈ E → e x = 0) → x = 0 := by
  intro x hx
  have hz (n j : ℕ) : obs x n j = 0 := by
    rw [← valCLM_apply]
    exact hx _ (Submodule.subset_span ⟨(n, j), rfl⟩)
  have hr (n : ℕ) : x.1 n = 0 := by
    have hlim : Tendsto (fun j : ℕ => obs x n j) atTop (𝓝 0) := by
      simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    exact (mul_eq_zero.mp (tendsto_nhds_unique (row_limit x n) hlim)).resolve_left (weight_pos n).ne'
  apply Prod.ext
  · ext n
    exact hr n
  · ext ⟨n,j⟩
    change x.2 (n,j) = 0
    simpa only [obs, hr n, mul_zero, zero_add] using hz n j

/-- On a unit vector at the n-th root, the observations have norm 1/(n+1). -/
lemma not_norming (hu : ∀ x : F, OMA.S_mo_279163.gauge E x ≤ ‖embed x‖) :
    ¬ ∃ r : ℝ, 0 < r ∧ ∀ x : F, r * ‖x‖ ≤ OMA.S_mo_279163.gauge E x := by
  rintro ⟨r, hr, h⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  change weight n < r at hn
  let spike : Roots := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun m : ℕ => if m = n then (1 : ℝ) else 0) 1 (fun m => by split <;> simp)
  let x : F := (spike, 0)
  have hx : 1 ≤ ‖x‖ := by
    have hroot := spike.norm_coe_le_norm n
    have hs : spike n = 1 := by simp [spike]
    rw [hs, norm_one] at hroot
    exact hroot.trans (norm_fst_le x)
  have hsmall : ‖embed x‖ ≤ weight n := by
    apply (BoundedContinuousFunction.norm_le (weight_pos n).le).2
    intro i
    rw [embed_apply]
    change ‖weight i.1 * spike i.1 + 0‖ ≤ weight n
    by_cases hm : i.1 = n
    · simp [spike, hm, abs_of_pos (weight_pos n), Real.norm_eq_abs]
    · simp [spike, hm, (weight_pos n).le]
  exact (not_le_of_gt hn) (calc
    r = r * 1 := (mul_one r).symm
    _ ≤ r * ‖x‖ := mul_le_mul_of_nonneg_left hx hr.le
    _ ≤ _ := (h x).trans ((hu x).trans hsmall))

/-- Uniform convergence of the observations and convergence in the gauge are equivalent.
The unit ball is closed under such limits by the recovery argument. -/
lemma unitBall_complete
    (upperBound : ∀ x : F, OMA.S_mo_279163.gauge E x ≤ ‖embed x‖)
    (lowerBound : ∀ x : F, ‖embed x‖ ≤ 2 * OMA.S_mo_279163.gauge E x)
    (closedBall : ∀ u : ℕ → F, (∀ m, ‖u m‖ ≤ 1) →
      CauchySeq (fun m => embed (u m)) →
      ∃ x : F, ‖x‖ ≤ 1 ∧ Tendsto (fun m => embed (u m)) atTop (𝓝 (embed x)))
    (u : ℕ → F) (hu : ∀ n, ‖u n‖ ≤ 1)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ,
      N ≤ i → N ≤ j → OMA.S_mo_279163.gauge E (u i - u j) < ε) :
    ∃ x : F, ‖x‖ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i : ℕ,
      N ≤ i → OMA.S_mo_279163.gauge E (u i - x) < ε := by
  have hc : CauchySeq (fun m => embed (u m)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun i hi j hj => ?_⟩
    change dist (embed (u i)) (embed (u j)) < ε
    rw [dist_eq_norm, ← embed_sub]
    have hsmall := hN i j hi hj
    linarith [lowerBound (u i - u j)]
  obtain ⟨x, hx, hconv⟩ := closedBall u hu hc
  refine ⟨x, hx, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv ε hε
  refine ⟨N, fun i hi => (upperBound _).trans_lt ?_⟩
  rw [embed_sub, ← dist_eq_norm]
  exact hN i hi

end GaugeExample

open GaugeExample in
theorem OMA.solution : type_of% @OMA.S_mo_279163.main := by
  intro h
  exact not_norming upper
    (h ℝ F E separates (unitBall_complete upper lower recover))
