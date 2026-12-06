import OMAStatements.S_mo_417348
import Mathlib
open MeasureTheory

namespace MO417348D

abbrev Sp := Fin 3 → ℝ

noncomputable def b (s : Sp) : ℝ := (1 + ‖s‖) ^ (-(4:ℝ))
noncomputable def f (s : Sp) : ℝ := 2 + Real.arctan (s 1)
noncomputable def g (s : Sp) : ℝ := 2 - Real.arctan (s 1)
noncomputable def d (s : Sp) : ℝ := 1 / (1 + (s 1) ^ 2)
noncomputable def e : Sp := Pi.single 1 1
noncomputable def k (x t : Sp) : ℝ := b (x - t)

lemma b_pos (s : Sp) : 0 < b s := Real.rpow_pos_of_pos (by positivity) _

lemma b_int : Integrable b := integrable_one_add_norm (by simp; norm_num)

lemma b_cont : Continuous b := by
  unfold b
  exact (continuous_const.add continuous_norm).rpow_const (fun x => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _))))

lemma b_neg (s : Sp) : b (-s) = b s := by simp [b]

lemma int_mul (h : Sp → ℝ) (hc : Continuous h) (C : ℝ) (hb : ∀ s, |h s| ≤ C) :
    Integrable (fun s => h s * b s) :=
  b_int.bdd_mul hc.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun s => by simpa [Real.norm_eq_abs] using hb s))

lemma f_cont : Continuous f := continuous_const.add (Real.continuous_arctan.comp (continuous_apply 1))
lemma g_cont : Continuous g := continuous_const.sub (Real.continuous_arctan.comp (continuous_apply 1))
lemma d_cont : Continuous d := by
  unfold d
  exact continuous_const.div (continuous_const.add ((continuous_apply 1).pow 2))
    (fun x => by positivity)

lemma f_bd (s : Sp) : |f s| ≤ 4 := by
  have h1 := Real.arctan_lt_pi_div_two (s 1)
  have h2 := Real.neg_pi_div_two_lt_arctan (s 1)
  have h3 := Real.pi_le_four
  unfold f; rw [abs_le]; constructor <;> linarith

lemma g_bd (s : Sp) : |g s| ≤ 4 := by
  have h1 := Real.arctan_lt_pi_div_two (s 1)
  have h2 := Real.neg_pi_div_two_lt_arctan (s 1)
  have h3 := Real.pi_le_four
  unfold g; rw [abs_le]; constructor <;> linarith

lemma d_pos (s : Sp) : 0 < d s := by unfold d; positivity

lemma d_bd (s : Sp) : |d s| ≤ 1 := by
  rw [abs_of_pos (d_pos s)]; unfold d
  rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (s 1)]

lemma negd_bd (s : Sp) : |(fun x => -d x) s| ≤ 1 := by simpa using d_bd s

lemma dir_f : OMA.S_mo_417348.direction (fun _ => e) f = d := by
  funext x
  unfold OMA.S_mo_417348.direction
  have h : HasDerivAt (fun s : ℝ => f (x + s • e)) (d x) 0 := by
    have h0 : HasDerivAt (fun s : ℝ => 2 + Real.arctan (x 1 + s)) (1 / (1 + (x 1 + 0) ^ 2) * 1) 0 :=
      (((hasDerivAt_id (0:ℝ)).const_add (x 1)).arctan).const_add 2
    have hfun : (fun s : ℝ => f (x + s • e)) = (fun s : ℝ => 2 + Real.arctan (x 1 + s)) := by
      funext s; simp [f, e]
    rw [hfun]; convert h0 using 1; simp [d]
  exact h.deriv

lemma dir_g : OMA.S_mo_417348.direction (fun _ => e) g = fun x => -d x := by
  funext x
  unfold OMA.S_mo_417348.direction
  have h : HasDerivAt (fun s : ℝ => g (x + s • e)) (-d x) 0 := by
    have h0 : HasDerivAt (fun s : ℝ => 2 - Real.arctan (x 1 + s)) (-(1 / (1 + (x 1 + 0) ^ 2) * 1)) 0 :=
      (((hasDerivAt_id (0:ℝ)).const_add (x 1)).arctan).const_sub 2
    have hfun : (fun s : ℝ => g (x + s • e)) = (fun s : ℝ => 2 - Real.arctan (x 1 + s)) := by
      funext s; simp [g, e]
    rw [hfun]; convert h0 using 1; simp [d]
  exact h.deriv

/-- The transform of any `h` is the constant `∫ h * b`. -/
lemma transform_eq (h : Sp → ℝ) (x : Sp) :
    OMA.S_mo_417348.transform k h x = ∫ s, h s * b s := by
  unfold OMA.S_mo_417348.transform k
  rw [← integral_sub_left_eq_self (fun s => h s * b s) volume x]
  congr 1; funext t; ring

lemma transform_int (h : Sp → ℝ) (hc : Continuous h) (C : ℝ) (hb : ∀ s, |h s| ≤ C) (x : Sp) :
    Integrable (fun t => k x t * h (x - t)) := by
  have := (int_mul h hc C hb).comp_sub_left x
  refine this.congr (Filter.Eventually.of_forall (fun t => ?_))
  simp only [k]; ring

lemma int_fg : (∫ s, f s * b s) = ∫ s, g s * b s := by
  rw [← integral_neg_eq_self (fun s => f s * b s) volume]
  congr 1; funext s
  show f (-s) * b (-s) = g s * b s
  rw [b_neg]; congr 1
  unfold f g; simp [Real.arctan_neg, sub_eq_add_neg]

lemma I_pos : 0 < ∫ s, d s * b s := by
  have hint := int_mul d d_cont 1 d_bd
  rw [integral_pos_iff_support_of_nonneg (fun s => (mul_pos (d_pos s) (b_pos s)).le) hint]
  have : Function.support (fun s => d s * b s) = Set.univ := by
    ext s; simpa using And.intro (d_pos s).ne' (b_pos s).ne'
  rw [this]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

lemma f_smooth : ContDiff ℝ ⊤ f :=
  contDiff_const.add (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 1))
lemma g_smooth : ContDiff ℝ ⊤ g :=
  contDiff_const.sub (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 1))

lemma f_pos (s : Sp) : 0 < f s := by
  have h2 := Real.neg_pi_div_two_lt_arctan (s 1)
  have h3 := Real.pi_le_four
  unfold f; linarith
lemma g_pos (s : Sp) : 0 < g s := by
  have h1 := Real.arctan_lt_pi_div_two (s 1)
  have h3 := Real.pi_le_four
  unfold g; linarith

end MO417348D

open MO417348D in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417348.main) := by
  intro hmain
  obtain ⟨F, hF⟩ := hmain k (fun _ => e) (fun x t => b_pos _)
  have h1 := hF f f_smooth f_pos (transform_int f f_cont 4 f_bd)
    (by rw [dir_f]; exact transform_int d d_cont 1 d_bd)
  have h2 := hF g g_smooth g_pos (transform_int g g_cont 4 g_bd)
    (by rw [dir_g]; exact transform_int _ d_cont.neg 1 negd_bd)
  rw [dir_f] at h1
  rw [dir_g] at h2
  have hT : OMA.S_mo_417348.transform k f = OMA.S_mo_417348.transform k g := by
    funext x; rw [transform_eq, transform_eq, int_fg]
  rw [hT, h2] at h1
  have h0 := congrFun h1 0
  rw [transform_eq, transform_eq] at h0
  have hneg : (∫ s, -d s * b s) = -∫ s, d s * b s := by
    rw [← integral_neg]; congr 1; funext s; ring
  rw [hneg] at h0
  linarith [I_pos]
