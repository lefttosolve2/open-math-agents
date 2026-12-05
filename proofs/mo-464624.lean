import OMAStatements.S_mo_464624

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace EntropyMoments

noncomputable def innerMoment (f : ℝ → ℝ) (q : ℕ) (x : ℝ) :=
  ∫ y in (0:ℝ)..1, y^q*f (x*y)

noncomputable def mixedMoment (f : ℝ → ℝ) (p q : ℕ) :=
  ∫ x in (0:ℝ)..1, x^p * innerMoment f q x

noncomputable def momentAt (f : ℝ → ℝ) (q : ℕ) (x : ℝ) := ∫ z in (0:ℝ)..x, z^q*f z

private theorem scale (f : ℝ → ℝ) (q : ℕ) (x : ℝ) :
    x^(q+1)*innerMoment f q x = momentAt f q x := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1) (fun z => z^q*f z) x
  simp only [mul_zero,mul_one,smul_eq_mul,mul_pow,mul_assoc,intervalIntegral.integral_const_mul] at h
  unfold innerMoment momentAt
  rw [← h,pow_succ]; ring

private theorem inner_cont {f : ℝ → ℝ} (hf : Continuous f) (q : ℕ) :
    Continuous (innerMoment f q) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

private theorem symm {f : ℝ → ℝ} (hf : Continuous f) (p q : ℕ) :
    mixedMoment f p q = mixedMoment f q p := by
  unfold mixedMoment innerMoment
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [intervalIntegral_intervalIntegral_swap (F := fun x y => x^p*(y^q*f (x*y))) (by
    have hc : Continuous (fun z : ℝ × ℝ => z.1^p*(z.2^q*f (z.1*z.2))) := by fun_prop
    apply (hc.continuousOn.integrableOn_compact ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))).mono_set
    rw [Set.uIoc_of_le zero_le_one]; exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)]
  congr 1
  funext u
  congr 1
  funext v
  rw [mul_comm v u]; ring

private theorem ordered {f : ℝ → ℝ} (hf : Continuous f) (q n : ℕ) :
    ((n:ℝ)+1) * mixedMoment f (q+1+n) q =
      momentAt f q 1 - momentAt f (q+1+n) 1 := by
  have hc (j : ℕ) : Continuous (fun x : ℝ => x^j*f x) := by fun_prop
  have der (j : ℕ) (x : ℝ) : HasDerivAt (momentAt f j) (x^j*f x) x :=
    intervalIntegral.integral_hasDerivAt_right ((hc j).intervalIntegrable 0 x)
      ((hc j).stronglyMeasurableAtFilter _ _) (hc j).continuousAt
  have hcont (j : ℕ) : Continuous (momentAt f j) := continuous_iff_continuousAt.mpr fun x => (der j x).continuousAt
  let F (x : ℝ) := x^(n+1)*momentAt f q x - momentAt f (q+1+n) x
  have hD (x : ℝ) : HasDerivAt F (((n:ℝ)+1) * (x^(q+1+n)*innerMoment f q x)) x := by
    convert (((hasDerivAt_pow (n+1) x).mul (der q x)).sub (der (q+1+n) x)) using 1 <;> try rfl
    rw [← scale]
    simp [Nat.cast_succ, pow_add, pow_succ]
    ring
  have hh := inner_cont hf q
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun x _ => hD x) ((by fun_prop :
       Continuous (fun x : ℝ => ((n:ℝ)+1)*(x^(q+1+n)*innerMoment f q x))).intervalIntegrable 0 1)
  simpa [F,mixedMoment,momentAt,intervalIntegral.integral_const_mul] using hI


open OMA.S_mo_464624

private theorem moment_identity {f : ℝ → ℝ} (hf : Continuous f) (p q : ℕ) (hne : p ≠ q) :
    mixedMoment f p q = (momentAt f q 1 - momentAt f p 1) / ((p:ℝ)-q) := by
  have asc (a b : ℕ) (h : a < b) :
      ((b:ℝ)-a) * mixedMoment f b a = momentAt f a 1 - momentAt f b 1 := by
    obtain ⟨n,hn⟩ : ∃ n, b = a+1+n := ⟨b-(a+1),by omega⟩
    subst b
    simp only [Nat.cast_add,Nat.cast_one]
    rw [show (a:ℝ)+1+n-a = n+1 by ring]
    exact ordered hf a n
  apply (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast hne))).mpr
  rcases lt_or_gt_of_ne hne with h|h
  · have hz := asc _ _ h
    rw [symm hf q p] at hz
    linarith only [hz]
  · simpa only [mul_comm] using asc _ _ h

private noncomputable def seqMoment (g : ℝ → ℝ) (i : ℕ) :=
  ∫ x in (0:ℝ)..1, x^(i+1)*g x

private theorem diff_int {g : ℝ → ℝ} (hg : Continuous g) (i j : ℕ) :
    difference (seqMoment g) j i = ∫ x in (0:ℝ)..1, (1-x)^j * x^(i+1)*g x := by
  induction j generalizing i with
  | zero => simp [difference,seqMoment]
  | succ j ih =>
    simp only [difference, ih]
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun x : ℝ => (1-x)^j*x^(i+1)*g x)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun x : ℝ => (1-x)^j*x^(i+1+1)*g x)).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x _
    ring

private theorem diagonal_series {g : ℝ → ℝ} (hg : Continuous g) (hpos : ∀ x ∈ Icc 0 1, 0 ≤ g x) :
    HasSum (fun j => difference (seqMoment g) j 0) (∫ x in (0:ℝ)..1, g x) := by
  let F (n : ℕ) (x : ℝ) := (1-(1-x)^n)*g x
  have hF (n : ℕ) : Continuous (F n) := by dsimp [F]; fun_prop
  have sum_range (n : ℕ) : ∑ j ∈ Finset.range n, difference (seqMoment g) j 0 =
      ∫ x in (0:ℝ)..1, F n x := by
    induction n with
    | zero => simp [F]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,diff_int hg,← intervalIntegral.integral_add
        ((hF n).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun x : ℝ => (1-x)^n*x^(0+1)*g x)).intervalIntegrable _ _)]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [F]; ring
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => ?_) _).mpr
  · simp_rw [sum_range]
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := g)
    · exact Filter.Eventually.of_forall fun n => (hF n).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro n
      apply Filter.Eventually.of_forall
      intro x hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      have h₁ : 0 ≤ 1-x := sub_nonneg.mpr hx.2
      have h₂ : 1-x ≤ 1 := by linarith [hx.1]
      have h₃ := hpos x ⟨hx.1.le,hx.2⟩
      have h₄ := pow_le_one₀ h₁ h₂ (n := n)
      simp only [F,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr h₄) h₃)]
      exact mul_le_of_le_one_left h₃ (sub_le_self _ (pow_nonneg h₁ _))
    · exact hg.intervalIntegrable _ _
    · apply Filter.Eventually.of_forall
      intro x hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hx.2)
        (by linarith [hx.1] : 1-x<1)
      simpa [F] using ((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul
        (tendsto_const_nhds (x := g x))
  · rw [diff_int hg]
    apply intervalIntegral.integral_nonneg zero_le_one
    intro x hx
    exact mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _) (pow_nonneg hx.1 _)) (hpos x hx)



private theorem kernel_cont : Continuous kernel := by
  have h₁ := Real.continuous_mul_log
  have h₂ := Real.continuous_mul_log.comp (continuous_const.sub continuous_id : Continuous (fun x : ℝ => 1-x))
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul (Real.continuous_exp.comp (h₁.add h₂))

private theorem kernel_nonneg (x : ℝ) (hx : x ∈ Icc 0 1) : 0 ≤ kernel x := by
  apply mul_nonneg _ (Real.exp_pos _).le
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
    (mul_le_of_le_one_right Real.pi_pos.le hx.2)

private theorem mixed_eq (p q : ℕ) : mixed p q = mixedMoment kernel p q := by
  unfold mixed mixedMoment innerMoment
  simp_rw [← intervalIntegral.integral_const_mul]
  simp only [mul_assoc]

theorem result : type_of% @OMA.S_mo_464624.main := by
  have distinct (p q : ℕ) (hne : p ≠ q) : mixed p q = divided p q :=
    (mixed_eq p q).trans (moment_identity kernel_cont p q hne)
  constructor
  · exact fun p q _ _ h => distinct p q h
  · intro p _
    let g (x : ℝ) := x^p * innerMoment kernel p x
    have hc := inner_cont kernel_cont p
    have hg : Continuous g := (continuous_id.pow p).mul hc
    have hp (x : ℝ) (hx : x ∈ Icc 0 1) : 0 ≤ g x := by
      apply mul_nonneg (pow_nonneg hx.1 _)
      apply intervalIntegral.integral_nonneg zero_le_one
      intro y hy
      exact mul_nonneg (pow_nonneg hy.1 _) (kernel_nonneg _ ⟨mul_nonneg hx.1 hy.1,
        (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩)
    have he : (fun i : ℕ => divided (p+1+i) p) = seqMoment g := by
      funext i
      rw [← distinct _ _ (by omega : p+1+i ≠ p),mixed_eq]
      unfold mixedMoment seqMoment
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [g]; ring
    rw [he,mixed_eq]
    exact diagonal_series hg hp

end EntropyMoments
theorem OMA.solution : type_of% @OMA.S_mo_464624.main := EntropyMoments.result
