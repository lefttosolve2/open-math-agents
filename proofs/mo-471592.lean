import OMAStatements.S_mo_471592

open OMA.S_mo_471592 MeasureTheory Filter

namespace MO471592

lemma pd_eval {d : ℕ} (G : ℝ → ℝ) (hG : Differentiable ℝ G) (k j : Fin d) (x : Fin d → ℝ) :
    pd (fun y : Fin d → ℝ => G (y k)) j x = if j = k then deriv G (x k) else 0 := by
  have h1 : HasFDerivAt (fun y : Fin d → ℝ => G (y k))
      (deriv G (x k) • (ContinuousLinearMap.proj k : (Fin d → ℝ) →L[ℝ] ℝ)) x :=
    (hG (x k)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply k x)
  unfold pd
  rw [h1.fderiv]
  by_cases h : j = k
  · subst h; simp
  · simp [h, Ne.symm h]

lemma pd_sumeval {d : ℕ} (F : ℝ → ℝ) (hF : Differentiable ℝ F) (j : Fin d) (x : Fin d → ℝ) :
    pd (fun y : Fin d → ℝ => ∑ i, F (y i)) j x = deriv F (x j) := by
  have h1 : HasFDerivAt (fun y : Fin d → ℝ => ∑ i, F (y i))
      (∑ i, deriv F (x i) • (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)) x := by
    apply HasFDerivAt.fun_sum
    intro i _
    exact (hF (x i)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply i x)
  unfold pd
  rw [h1.fderiv]
  simp [Pi.single_apply]

lemma pd_add {d : ℕ} (h1 h2 : (Fin d → ℝ) → ℝ) (a : Differentiable ℝ h1) (b : Differentiable ℝ h2)
    (i : Fin d) (x : Fin d → ℝ) :
    pd (fun y => h1 y + h2 y) i x = pd h1 i x + pd h2 i x := by
  unfold pd
  rw [fderiv_fun_add (a x) (b x)]
  rfl

lemma pd_const {d : ℕ} (i : Fin d) (x : Fin d → ℝ) : pd (fun _ : Fin d → ℝ => (0 : ℝ)) i x = 0 := by
  simp [pd]

/-- index of a diagonal matrix -/
lemma index_diag {d : ℕ} (v : Fin d → ℝ) :
    ((Matrix.diagonal v).charpoly.roots.filter (fun t => t < 0)).card
      = (Finset.univ.filter (fun i => v i < 0)).card := by
  rw [Matrix.charpoly_diagonal]
  have : (∏ i, (Polynomial.X - Polynomial.C (v i))) =
      ((Finset.univ.val.map v).map (fun a => Polynomial.X - Polynomial.C a)).prod := by
    simp [Finset.prod, Function.comp_def]
  rw [this, Polynomial.roots_multiset_prod_X_sub_C, Multiset.filter_map, Multiset.card_map]
  rfl

noncomputable def E (l s : ℝ) : ℝ := Real.exp (-(((s - 1/2) / l) ^ 2))
noncomputable def B0 (l s : ℝ) : ℝ := 3/2 * l ^ 2 * E l s
noncomputable def B1 (l s : ℝ) : ℝ := -3 * (s - 1/2) * E l s
noncomputable def B2 (l s : ℝ) : ℝ := (-3 + 6 * ((s - 1/2) / l) ^ 2) * E l s

lemma hasDeriv_E (l : ℝ) (hl : 0 < l) (s : ℝ) :
    HasDerivAt (E l) (-(2 * (s - 1/2) / l ^ 2) * E l s) s := by
  have h0 := ((((hasDerivAt_id s).sub_const (1/2)).div_const l).pow 2).neg
  have h : HasDerivAt (fun s : ℝ => -(((s - 1/2) / l) ^ 2)) (-(2 * (s - 1/2) / l ^ 2)) s := by
    refine h0.congr_deriv ?_
    simp
    field_simp
  have h2 := h.exp
  show HasDerivAt (fun s : ℝ => Real.exp (-(((s - 1/2) / l) ^ 2))) _ s
  refine h2.congr_deriv ?_
  unfold E
  ring

lemma hasDeriv_B0 (l : ℝ) (hl : 0 < l) (s : ℝ) : HasDerivAt (B0 l) (B1 l s) s := by
  have h2 := (hasDeriv_E l hl s).const_mul (3/2 * l ^ 2)
  show HasDerivAt (fun s : ℝ => 3/2 * l ^ 2 * E l s) _ s
  refine h2.congr_deriv ?_
  unfold B1
  field_simp

lemma hasDeriv_B1 (l : ℝ) (hl : 0 < l) (s : ℝ) : HasDerivAt (B1 l) (B2 l s) s := by
  have h1 := (((hasDerivAt_id s).sub_const (1/2)).const_mul (-3))
  have h2 := h1.mul (hasDeriv_E l hl s)
  show HasDerivAt (fun s : ℝ => -3 * (id s - 1/2) * E l s) _ s
  refine h2.congr_deriv ?_
  unfold B2
  simp only [id]
  field_simp
  ring

lemma diff_B0 (l : ℝ) (hl : 0 < l) : Differentiable ℝ (B0 l) :=
  fun s => (hasDeriv_B0 l hl s).differentiableAt
lemma diff_B1 (l : ℝ) (hl : 0 < l) : Differentiable ℝ (B1 l) :=
  fun s => (hasDeriv_B1 l hl s).differentiableAt
lemma deriv_B0 (l : ℝ) (hl : 0 < l) (s : ℝ) : deriv (B0 l) s = B1 l s := (hasDeriv_B0 l hl s).deriv
lemma deriv_B1 (l : ℝ) (hl : 0 < l) (s : ℝ) : deriv (B1 l) s = B2 l s := (hasDeriv_B1 l hl s).deriv

lemma key_bound (l u : ℝ) (hl0 : 0 < l) (hl1 : l ≤ 1) :
    (3/2 * l ^ 2 * Real.exp (-(u ^ 2))) ^ 2 + (-3 * (l * u) * Real.exp (-(u ^ 2))) ^ 2
      + ((-3 + 6 * u ^ 2) * Real.exp (-(u ^ 2))) ^ 2 ≤ 200 * Real.exp (-(u ^ 2)) := by
  set e := Real.exp (-(u ^ 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := by
    rw [he, Real.exp_le_one_iff]; nlinarith [sq_nonneg u]
  have hexp : Real.exp (u ^ 2) * e = 1 := by
    rw [he, ← Real.exp_add]; simp
  have h1 : u ^ 2 * e ≤ 1 := by
    have : u ^ 2 ≤ Real.exp (u ^ 2) := by linarith [Real.add_one_le_exp (u ^ 2)]
    calc u ^ 2 * e ≤ Real.exp (u ^ 2) * e := mul_le_mul_of_nonneg_right this he0.le
      _ = 1 := hexp
  have h2 : u ^ 4 * e ≤ 2 := by
    have hq := Real.quadratic_le_exp_of_nonneg (sq_nonneg u)
    have : u ^ 4 ≤ 2 * Real.exp (u ^ 2) := by nlinarith [sq_nonneg u]
    calc u ^ 4 * e ≤ 2 * Real.exp (u ^ 2) * e := mul_le_mul_of_nonneg_right this he0.le
      _ = 2 := by rw [mul_assoc, hexp]; ring
  have hl2 : l ^ 2 ≤ 1 := by nlinarith
  have hl4 : l ^ 4 ≤ 1 := by nlinarith
  have ee : e ^ 2 ≤ e := by nlinarith
  have t1 : (3/2 * l ^ 2 * e) ^ 2 ≤ 9/4 * e := by
    have : (3/2 * l ^ 2 * e) ^ 2 = 9/4 * l ^ 4 * e ^ 2 := by ring
    rw [this]; nlinarith
  have t2 : (-3 * (l * u) * e) ^ 2 ≤ 9 * e := by
    have : (-3 * (l * u) * e) ^ 2 = 9 * l ^ 2 * (u ^ 2 * e) * e := by ring
    rw [this]
    have a : l ^ 2 * (u ^ 2 * e) ≤ 1 := by
      nlinarith [mul_nonneg (sq_nonneg l) (mul_nonneg (sq_nonneg u) he0.le)]
    nlinarith
  have t3 : ((-3 + 6 * u ^ 2) * e) ^ 2 ≤ 162 * e := by
    have : ((-3 + 6 * u ^ 2) * e) ^ 2 =
        (9 * e ^ 2 - 36 * u ^ 2 * e * e + 36 * (u ^ 4 * e) * e) := by ring
    rw [this]
    nlinarith [mul_nonneg (sq_nonneg u) he0.le, mul_nonneg (mul_nonneg (sq_nonneg u) he0.le) he0.le]
  nlinarith

noncomputable def F0 (s : ℝ) : ℝ := (s - 1/2) ^ 2 / 2

noncomputable def f0 {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, F0 (x i)

noncomputable def bb {d : ℕ} (i0 : Fin d) (l : ℝ) (x : Fin d → ℝ) : ℝ := B0 l (x i0)

lemma hasDeriv_F0 (s : ℝ) : HasDerivAt F0 (s - 1/2) s := by
  have h := (((hasDerivAt_id s).sub_const (1/2)).pow 2).div_const 2
  refine h.congr_deriv ?_
  simp

lemma diff_F0 : Differentiable ℝ F0 := fun s => (hasDeriv_F0 s).differentiableAt

lemma pd_f0 {d : ℕ} (j : Fin d) (x : Fin d → ℝ) : pd f0 j x = x j - 1/2 := by
  have := pd_sumeval (d := d) F0 diff_F0 j x
  rw [(hasDeriv_F0 (x j)).deriv] at this
  exact this

lemma pd_f0_fun {d : ℕ} (j : Fin d) : pd (f0 (d := d)) j = fun y => y j - 1/2 := by
  funext y; exact pd_f0 j y

lemma diff_f0 {d : ℕ} : Differentiable ℝ (f0 (d := d)) := by
  unfold f0 F0; fun_prop

lemma diff_pd_f0 {d : ℕ} (j : Fin d) : Differentiable ℝ (pd (f0 (d := d)) j) := by
  rw [pd_f0_fun]; fun_prop

lemma hess_f0 {d : ℕ} (x : Fin d → ℝ) : hess (f0 (d := d)) x = Matrix.diagonal (fun _ => (1 : ℝ)) := by
  ext i j
  have h1 : pd (pd (f0 (d := d)) j) i x = if i = j then 1 else 0 := by
    rw [pd_f0_fun j]
    have := pd_eval (d := d) (fun s : ℝ => s - 1/2) (by fun_prop) j i x
    rw [this]
    simp
  simp only [hess, Matrix.of_apply, h1, Matrix.diagonal_apply]

lemma diff_bb {d : ℕ} (i0 : Fin d) (l : ℝ) (hl : 0 < l) : Differentiable ℝ (bb i0 l) :=
  (diff_B0 l hl).comp (differentiable_apply i0)

lemma pd_bb {d : ℕ} (i0 : Fin d) (l : ℝ) (hl : 0 < l) (j : Fin d) (x : Fin d → ℝ) :
    pd (bb i0 l) j x = if j = i0 then B1 l (x i0) else 0 := by
  have := pd_eval (d := d) (B0 l) (diff_B0 l hl) i0 j x
  rw [deriv_B0 l hl] at this
  exact this

lemma pd_bb_fun {d : ℕ} (i0 : Fin d) (l : ℝ) (hl : 0 < l) (j : Fin d) :
    pd (bb i0 l) j = fun y => if j = i0 then B1 l (y i0) else 0 := by
  funext y; exact pd_bb i0 l hl j y

lemma diff_pd_bb {d : ℕ} (i0 : Fin d) (l : ℝ) (hl : 0 < l) (j : Fin d) :
    Differentiable ℝ (pd (bb i0 l) j) := by
  rw [pd_bb_fun i0 l hl j]
  by_cases h : j = i0
  · simp only [h, if_true]
    exact (diff_B1 l hl).comp (differentiable_apply i0)
  · simp only [h, if_false]
    exact differentiable_const _

lemma hess_bb {d : ℕ} (i0 : Fin d) (l : ℝ) (hl : 0 < l) (x : Fin d → ℝ) (i j : Fin d) :
    hess (bb i0 l) x i j = if i = i0 then (if j = i0 then B2 l (x i0) else 0) else 0 := by
  simp only [hess, Matrix.of_apply]
  rw [pd_bb_fun i0 l hl j]
  by_cases h : j = i0
  · simp only [h, if_true]
    have := pd_eval (d := d) (B1 l) (diff_B1 l hl) i0 i x
    rw [deriv_B1 l hl] at this
    exact this
  · simp only [h, if_false, ite_self]
    exact pd_const i x

noncomputable def gg {d : ℕ} (i0 : Fin d) (l : ℝ) (x : Fin d → ℝ) : ℝ := f0 x + bb i0 l x

lemma pd_gg {d : ℕ} (i0 : Fin d) (l : ℝ) (hl : 0 < l) (j : Fin d) :
    pd (gg i0 l) j = fun y => pd f0 j y + pd (bb i0 l) j y := by
  funext y
  exact pd_add f0 (bb i0 l) diff_f0 (diff_bb i0 l hl) j y

lemma hess_gg {d : ℕ} (i0 : Fin d) (l : ℝ) (hl : 0 < l) (x : Fin d → ℝ) (i j : Fin d) :
    hess (gg i0 l) x i j = hess f0 x i j + hess (bb i0 l) x i j := by
  simp only [hess, Matrix.of_apply]
  rw [pd_gg i0 l hl j]
  exact pd_add (pd f0 j) (pd (bb i0 l) j) (diff_pd_f0 j) (diff_pd_bb i0 l hl j) i x

lemma contDiff_gg {d : ℕ} (i0 : Fin d) (l : ℝ) : ContDiff ℝ 2 (gg i0 l) := by
  unfold gg f0 bb F0 B0 E
  fun_prop

lemma contDiff_f0 {d : ℕ} : ContDiff ℝ 2 (f0 (d := d)) := by
  unfold f0 F0
  fun_prop

noncomputable def cc (d : ℕ) : Fin d → ℝ := fun _ => 1/2

lemma cube_mem (d : ℕ) : cc d ∈ cube d := by
  intro i _
  exact ⟨by norm_num [cc], by norm_num [cc]⟩

lemma index_f0 {d : ℕ} (x : Fin d → ℝ) : index (f0 (d := d)) x = 0 := by
  unfold index
  rw [hess_f0, index_diag]
  simp

lemma index_gg {d : ℕ} (i0 : Fin d) (l : ℝ) (hl : 0 < l) :
    index (gg i0 l) (cc d) = 1 := by
  have hm : hess (gg i0 l) (cc d) = Matrix.diagonal (fun i => if i = i0 then (-2 : ℝ) else 1) := by
    ext i j
    rw [hess_gg i0 l hl, hess_f0, hess_bb i0 l hl, Matrix.diagonal_apply, Matrix.diagonal_apply]
    have hB : B2 l (cc d i0) = -3 := by
      simp [B2, E, cc]
    rw [hB]
    by_cases hi : i = i0 <;> by_cases hj : j = i0 <;> by_cases hij : i = j <;> first | (simp_all; done) | (simp_all; norm_num)
  unfold index
  rw [hm, index_diag]
  have : (Finset.univ.filter (fun i : Fin d => (if i = i0 then (-2 : ℝ) else 1) < 0)) = {i0} := by
    ext i
    by_cases h : i = i0 <;> simp [h]
  rw [this]
  simp

lemma crit_gg {d : ℕ} (i0 : Fin d) (l : ℝ) (hl : 0 < l) (j : Fin d) : pd (gg i0 l) j (cc d) = 0 := by
  rw [pd_gg i0 l hl j]
  simp only
  rw [pd_f0, pd_bb i0 l hl]
  simp [cc, B1]

lemma sub_gg {d : ℕ} (i0 : Fin d) (l : ℝ) :
    (fun x : Fin d → ℝ => gg i0 l x - f0 x) = bb i0 l := by
  funext x
  simp [gg]


lemma E_eq (l s : ℝ) (hl : 0 < l) : E l s = Real.exp (-(1 / l ^ 2) * (s - 1/2) ^ 2) := by
  unfold E
  congr 1
  field_simp

lemma gauss_int (l : ℝ) (hl : 0 < l) : ∫ s, E l s = l * Real.sqrt Real.pi := by
  have hb : (0 : ℝ) < 1 / l ^ 2 := by positivity
  have h1 : (fun s => E l s) = fun s => (fun x : ℝ => Real.exp (-(1 / l ^ 2) * x ^ 2)) (s - 1/2) := by
    funext s; exact E_eq l s hl
  rw [h1, integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(1 / l ^ 2) * x ^ 2)) (1/2),
    integral_gaussian]
  have : Real.pi / (1 / l ^ 2) = l ^ 2 * Real.pi := by field_simp
  rw [this, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le]

lemma integrable_E (l : ℝ) (hl : 0 < l) : Integrable (fun s => E l s) := by
  have hb : (0 : ℝ) < 1 / l ^ 2 := by positivity
  have h1 : (fun s => E l s) = fun s => (fun x : ℝ => Real.exp (-(1 / l ^ 2) * x ^ 2)) (s - 1/2) := by
    funext s; exact E_eq l s hl
  rw [h1]
  exact (integrable_exp_neg_mul_sq hb).comp_sub_right (1/2)

lemma E_pos (l s : ℝ) : 0 < E l s := Real.exp_pos _

lemma continuous_E (l : ℝ) : Continuous (fun s => E l s) := by
  unfold E; fun_prop

lemma cube_integral {d : ℕ} (i0 : Fin d) (Ψ : ℝ → ℝ) (hΨ : Continuous Ψ) :
    ∫ x in cube d, Ψ (x i0) = ∫ s in Set.Icc (0 : ℝ) 1, Ψ s := by
  have hv : (volume : Measure (Fin d → ℝ)).restrict (cube d) =
      Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc 0 1)) := by
    rw [volume_pi]
    exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ => Set.Icc 0 1)
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  rw [hv]
  exact integral_comp_eval (μ := fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc 0 1))
    (i := i0) (f := Ψ) hΨ.aestronglyMeasurable

lemma integrand_eq {d : ℕ} (i0 : Fin d) (l : ℝ) (hl : 0 < l) (x : Fin d → ℝ) :
    (bb i0 l x) ^ 2 + ∑ i, (pd (bb i0 l) i x) ^ 2 + ∑ i, ∑ j, (hess (bb i0 l) x i j) ^ 2
      = B0 l (x i0) ^ 2 + B1 l (x i0) ^ 2 + B2 l (x i0) ^ 2 := by
  have h1 : ∑ i, (pd (bb i0 l) i x) ^ 2 = B1 l (x i0) ^ 2 := by
    simp [pd_bb i0 l hl, ite_pow]
  have h2 : ∑ i, ∑ j, (hess (bb i0 l) x i j) ^ 2 = B2 l (x i0) ^ 2 := by
    simp [hess_bb i0 l hl, ite_pow]
  rw [h1, h2]
  rfl

lemma sob_bound {d : ℕ} (i0 : Fin d) (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1) :
    0 ≤ sobSq (bb i0 l) ∧ sobSq (bb i0 l) ≤ 200 * (l * Real.sqrt Real.pi) := by
  have hnn : ∀ x : Fin d → ℝ, 0 ≤ (bb i0 l x) ^ 2 + ∑ i, (pd (bb i0 l) i x) ^ 2
      + ∑ i, ∑ j, (hess (bb i0 l) x i j) ^ 2 := by
    intro x; positivity
  refine ⟨integral_nonneg hnn, ?_⟩
  unfold sobSq
  have hcomp : IsCompact (cube d) := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hint : IntegrableOn (fun x : Fin d → ℝ => 200 * E l (x i0)) (cube d) := by
    apply ContinuousOn.integrableOn_compact hcomp
    have := continuous_E l
    fun_prop
  calc ∫ x in cube d, ((bb i0 l x) ^ 2 + ∑ i, (pd (bb i0 l) i x) ^ 2
          + ∑ i, ∑ j, (hess (bb i0 l) x i j) ^ 2)
      ≤ ∫ x in cube d, 200 * E l (x i0) := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall hnn
        · exact hint
        · apply Filter.Eventually.of_forall
          intro x
          dsimp only
          rw [integrand_eq i0 l hl]
          have hu := key_bound l ((x i0 - 1/2) / l) hl hl1
          have e1 : l * ((x i0 - 1/2) / l) = x i0 - 1/2 := by field_simp
          rw [e1] at hu
          have := hu
          unfold B0 B1 B2 E
          exact this
    _ = 200 * ∫ s in Set.Icc (0 : ℝ) 1, E l s := by
        rw [integral_const_mul]
        congr 1
        exact cube_integral i0 (fun s => E l s) (continuous_E l)
    _ ≤ 200 * ∫ s, E l s := by
        have : ∫ s in Set.Icc (0 : ℝ) 1, E l s ≤ ∫ s, E l s :=
          setIntegral_le_integral (integrable_E l hl)
            (Filter.Eventually.of_forall (fun s => (E_pos l s).le))
        linarith
    _ = 200 * (l * Real.sqrt Real.pi) := by rw [gauss_int l hl]

noncomputable def lam (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma lam_pos (n : ℕ) : 0 < lam n := by unfold lam; positivity

lemma lam_le (n : ℕ) : lam n ≤ 1 := by
  unfold lam
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end MO471592

open MO471592 in
theorem OMA.solution : type_of% @OMA.S_mo_471592.main := by
  intro d hd
  let i0 : Fin d := ⟨0, hd⟩
  refine ⟨f0, fun n => gg i0 (lam n), contDiff_f0, fun n => contDiff_gg _ _, ?_, ?_, ?_, ?_⟩
  · intro x _ hcrit
    have hx : ∀ i, x i = 1 / 2 := by
      intro i
      have := hcrit i
      rw [pd_f0] at this
      linarith
    refine ⟨?_, fun i => ?_⟩
    · rw [hess_f0]
      simp
    · rw [hx i]
      constructor <;> norm_num
  · have hle : ∀ n, 0 ≤ sobSq (fun x => gg i0 (lam n) x - f0 x) ∧
        sobSq (fun x => gg i0 (lam n) x - f0 x) ≤ 200 * (lam n * Real.sqrt Real.pi) := by
      intro n
      rw [sub_gg]
      exact sob_bound i0 (lam n) (lam_pos n) (lam_le n)
    have hlim : Tendsto (fun n => 200 * (lam n * Real.sqrt Real.pi)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => lam n) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (h1.mul_const (Real.sqrt Real.pi)).const_mul 200
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => (hle n).1) (fun n => (hle n).2)
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨_, _, hidx⟩
    rw [index_f0] at hidx
    exact absurd hidx (by norm_num)
  · intro n
    exact ⟨cc d, cube_mem d, crit_gg i0 _ (lam_pos n), index_gg i0 _ (lam_pos n)⟩

