import OMAStatements.S_mo_417348

namespace OMA.X_mo_417348
open MeasureTheory OMA.S_mo_417348

noncomputable def w (s : Space) : ℝ := ∏ i, Real.exp (-(s i) ^ 2)
def e0 : Space := Pi.single 0 1
noncomputable def f1 (s : Space) : ℝ := 2 + Real.arctan (s 0)
noncomputable def f2 (s : Space) : ℝ := 2 - Real.arctan (s 0)
noncomputable def D1 (s : Space) : ℝ := 1 / (1 + (s 0) ^ 2)

theorem w_pos (s : Space) : 0 < w s := Finset.prod_pos fun i _ => Real.exp_pos _

theorem w_int : Integrable w := by
  have h : ∀ i : Fin 3, Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := fun i => by
    have := integrable_exp_neg_mul_sq (b := 1) one_pos
    simpa using this
  have := Integrable.fintype_prod (f := fun (_ : Fin 3) (x : ℝ) => Real.exp (-x ^ 2)) h
  rw [← volume_pi] at this
  exact this

theorem w_mul_int (g : Space → ℝ) (hg : Continuous g) (C : ℝ) (hC : ∀ s, ‖g s‖ ≤ C) :
    Integrable (fun s => w s * g s) :=
  w_int.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hC)

theorem transform_eq (f : Space → ℝ) (x : Space) :
    transform (fun x t => w (x - t)) f x = ∫ s, w s * f s :=
  integral_sub_left_eq_self (fun s => w s * f s) volume x

theorem int_cond (f : Space → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ s, ‖f s‖ ≤ C) (x : Space) :
    Integrable (fun t => (fun x t => w (x - t)) x t * f (x - t)) :=
  (w_mul_int f hf C hC).comp_sub_left x

theorem dir1 : direction (fun _ => e0) f1 = D1 := by
  funext x
  unfold direction
  have h : (fun s : ℝ => f1 (x + s • e0)) = fun s => 2 + Real.arctan (x 0 + s) := by
    funext s; simp [f1, e0]
  rw [h]
  have hd := (((hasDerivAt_id (0 : ℝ)).const_add (x 0)).arctan).const_add 2
  simp only [id, add_zero, mul_one] at hd
  rw [hd.deriv]
  simp [D1]

theorem dir2 : direction (fun _ => e0) f2 = fun s => - D1 s := by
  funext x
  unfold direction
  have h : (fun s : ℝ => f2 (x + s • e0)) = fun s => 2 - Real.arctan (x 0 + s) := by
    funext s; simp [f2, e0]
  rw [h]
  have hd := (((hasDerivAt_id (0 : ℝ)).const_add (x 0)).arctan).const_sub 2
  simp only [id, add_zero, mul_one] at hd
  rw [hd.deriv]
  simp [D1]

noncomputable def Rf (s : Space) : Space := fun i => if i = 0 then -s i else s i

theorem Rf_inv : Function.Involutive Rf := by
  intro s; funext i; unfold Rf; split_ifs <;> simp

theorem Rf_meas : Measurable Rf := by
  apply measurable_pi_lambda
  intro i
  unfold Rf
  split_ifs
  · exact (measurable_pi_apply i).neg
  · exact measurable_pi_apply i

theorem Rf_mp : MeasurePreserving Rf volume volume := by
  have h := measurePreserving_pi (fun _ : Fin 3 => (volume : Measure ℝ))
    (fun _ : Fin 3 => (volume : Measure ℝ))
    (f := fun i => if i = 0 then (fun x : ℝ => -x) else id) (fun i => by
      split_ifs
      · exact Measure.measurePreserving_neg volume
      · exact MeasurePreserving.id volume)
  rw [← volume_pi] at h
  have e : Rf = fun a i => (if i = 0 then (fun x : ℝ => -x) else id) (a i) := by
    funext s i; unfold Rf; split_ifs <;> rfl
  rw [e]; exact h

theorem int_reflect : ∫ s, w s * f2 s = ∫ s, w s * f1 s := by
  let Re : Space ≃ᵐ Space := MeasurableEquiv.ofInvolutive Rf Rf_inv Rf_meas
  have h := Rf_mp.integral_comp' (f := Re) (fun s => w s * f1 s)
  rw [← h]
  congr 1
  funext s
  have hw : w (Rf s) = w s := by
    unfold w Rf
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hf : f1 (Rf s) = f2 s := by
    simp [f1, f2, Rf, Real.arctan_neg, sub_eq_add_neg]
  show w s * f2 s = w (Rf s) * f1 (Rf s)
  rw [hw, hf]

theorem D1_bd (s : Space) : ‖D1 s‖ ≤ 1 := by
  have h : 0 < 1 + (s 0) ^ 2 := by positivity
  rw [Real.norm_eq_abs, D1, abs_of_pos (by positivity)]
  rw [div_le_one h]; nlinarith [sq_nonneg (s 0)]

theorem D1_cont : Continuous D1 := by
  unfold D1
  apply Continuous.div continuous_const
  · exact continuous_const.add ((continuous_apply 0).pow 2)
  · intro s; positivity

theorem pos_int : 0 < ∫ s, w s * D1 s := by
  have hi := w_mul_int D1 D1_cont 1 D1_bd
  have hp : ∀ s, 0 < w s * D1 s := fun s => mul_pos (w_pos s) (by unfold D1; positivity)
  rw [integral_pos_iff_support_of_nonneg (fun s => (hp s).le) hi]
  have : Function.support (fun s => w s * D1 s) = Set.univ := by
    ext s; simp only [Function.mem_support, Set.mem_univ, iff_true]; exact (hp s).ne'
  rw [this]
  simp

theorem f_bd1 (s : Space) : ‖f1 s‖ ≤ 4 := by
  have := Real.neg_pi_div_two_lt_arctan (s 0)
  have := Real.arctan_lt_pi_div_two (s 0)
  have := Real.pi_lt_four
  rw [Real.norm_eq_abs, abs_le]; unfold f1; constructor <;> linarith

theorem f_bd2 (s : Space) : ‖f2 s‖ ≤ 4 := by
  have := Real.neg_pi_div_two_lt_arctan (s 0)
  have := Real.arctan_lt_pi_div_two (s 0)
  have := Real.pi_lt_four
  rw [Real.norm_eq_abs, abs_le]; unfold f2; constructor <;> linarith

theorem X_disproof : ¬ (∀ (k : Space → Space → ℝ) (v : Space → Space), (∀ x t, 0 < k x t) →
      ∃ F : (Space → ℝ) → (Space → ℝ), ∀ f : Space → ℝ,
        ContDiff ℝ ⊤ f → (∀ x, 0 < f x) →
        (∀ x, Integrable (fun t => k x t * f (x - t))) →
        (∀ x, Integrable (fun t => k x t * direction v f (x - t))) →
        F (transform k f) = transform k (direction v f)) := by
  intro h
  obtain ⟨F, hF⟩ := h (fun x t => w (x - t)) (fun _ => e0) (fun x t => w_pos _)
  have hc1 : Continuous f1 := continuous_const.add (Real.continuous_arctan.comp (continuous_apply 0))
  have hc2 : Continuous f2 := continuous_const.sub (Real.continuous_arctan.comp (continuous_apply 0))
  have h1 := hF f1 (contDiff_const.add (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 0)))
    (fun x => by
      have := Real.neg_pi_div_two_lt_arctan (x 0); have := Real.pi_lt_four
      unfold f1; linarith)
    (int_cond f1 hc1 4 f_bd1)
    (by rw [dir1]; exact int_cond D1 D1_cont 1 D1_bd)
  have h2 := hF f2 (contDiff_const.sub (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 0)))
    (fun x => by
      have := Real.arctan_lt_pi_div_two (x 0); have := Real.pi_lt_four
      unfold f2; linarith)
    (int_cond f2 hc2 4 f_bd2)
    (by rw [dir2]; exact int_cond (fun s => -D1 s) D1_cont.neg 1 (fun s => by
      rw [norm_neg]; exact D1_bd s))
  have hT : transform (fun x t => w (x - t)) f1 = transform (fun x t => w (x - t)) f2 := by
    funext x; rw [transform_eq, transform_eq, int_reflect]
  rw [hT, h2, dir1, dir2] at h1
  have h3 := congrFun h1 0
  rw [transform_eq, transform_eq] at h3
  have h4 : ∫ s, w s * -D1 s = -∫ s, w s * D1 s := by
    rw [← integral_neg]; congr 1; funext s; ring
  rw [h4] at h3
  have := pos_int
  linarith

end OMA.X_mo_417348

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417348.main) := OMA.X_mo_417348.X_disproof
