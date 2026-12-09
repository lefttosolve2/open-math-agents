import OMAStatements.S_mo_307352

open OMA.S_mo_307352

namespace OMA.Aux307352

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℝ

noncomputable def rho (g : SL2) : ℝ := Real.sqrt ((g.1 0 0) ^ 2 + (g.1 1 0) ^ 2)

lemma det_eq (g : SL2) : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  exact h

lemma sq_pos (g : SL2) : 0 < (g.1 0 0) ^ 2 + (g.1 1 0) ^ 2 := by
  have h := det_eq g
  by_contra hc
  have ha : g.1 0 0 = 0 := by nlinarith [sq_nonneg (g.1 0 0), sq_nonneg (g.1 1 0)]
  have hc' : g.1 1 0 = 0 := by nlinarith [sq_nonneg (g.1 0 0), sq_nonneg (g.1 1 0)]
  rw [ha, hc'] at h
  norm_num at h

lemma rho_pos (g : SL2) : 0 < rho g := Real.sqrt_pos.2 (sq_pos g)

lemma rho_sq (g : SL2) : rho g ^ 2 = (g.1 0 0) ^ 2 + (g.1 1 0) ^ 2 :=
  Real.sq_sqrt (sq_pos g).le

lemma continuous_rho : Continuous rho := by
  unfold rho
  have h1 : Continuous fun g : SL2 => g.1 0 0 := by fun_prop
  have h2 : Continuous fun g : SL2 => g.1 1 0 := by fun_prop
  exact Real.continuous_sqrt.comp ((h1.pow 2).add (h2.pow 2))

noncomputable def uu (t : ℝ) (g : SL2) : ℝ := (1 - t) + t * rho g

lemma uu_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (g : SL2) : 0 < uu t g := by
  unfold uu
  have := rho_pos g
  rcases eq_or_lt_of_le ht0 with h | h
  · rw [← h]; norm_num
  · nlinarith

noncomputable def Hmat (t : ℝ) (g : SL2) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![g.1 0 0 / rho g * uu t g,
     g.1 0 0 / rho g * (t * (g.1 0 0 * g.1 0 1 + g.1 1 0 * g.1 1 1) / rho g)
       - g.1 1 0 / rho g * (1 / uu t g);
     g.1 1 0 / rho g * uu t g,
     g.1 1 0 / rho g * (t * (g.1 0 0 * g.1 0 1 + g.1 1 0 * g.1 1 1) / rho g)
       + g.1 0 0 / rho g * (1 / uu t g)]

lemma Hmat_det {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (g : SL2) : (Hmat t g).det = 1 := by
  have hu := uu_pos ht0 ht1 g
  have hr := rho_pos g
  have hs := rho_sq g
  rw [Hmat, Matrix.det_fin_two_of]
  field_simp
  nlinarith [hs]

lemma continuous_Hmat :
    Continuous fun p : unitInterval × SL2 => Hmat (p.1 : ℝ) p.2 := by
  have ha : Continuous fun p : unitInterval × SL2 => p.2.1 0 0 := by fun_prop
  have hb : Continuous fun p : unitInterval × SL2 => p.2.1 0 1 := by fun_prop
  have hc : Continuous fun p : unitInterval × SL2 => p.2.1 1 0 := by fun_prop
  have hd : Continuous fun p : unitInterval × SL2 => p.2.1 1 1 := by fun_prop
  have ht : Continuous fun p : unitInterval × SL2 => (p.1 : ℝ) := by fun_prop
  have hr : Continuous fun p : unitInterval × SL2 => rho p.2 :=
    continuous_rho.comp continuous_snd
  have hu : Continuous fun p : unitInterval × SL2 => uu (p.1 : ℝ) p.2 := by
    unfold uu
    exact (continuous_const.sub ht).add (ht.mul hr)
  have hrne : ∀ p : unitInterval × SL2, rho p.2 ≠ 0 := fun p => (rho_pos p.2).ne'
  have hune : ∀ p : unitInterval × SL2, uu (p.1 : ℝ) p.2 ≠ 0 :=
    fun p => (uu_pos p.1.2.1 p.1.2.2 p.2).ne'
  have har : Continuous fun p : unitInterval × SL2 => p.2.1 0 0 / rho p.2 := ha.div hr hrne
  have hcr : Continuous fun p : unitInterval × SL2 => p.2.1 1 0 / rho p.2 := hc.div hr hrne
  have hs : Continuous fun p : unitInterval × SL2 =>
      (p.1 : ℝ) * (p.2.1 0 0 * p.2.1 0 1 + p.2.1 1 0 * p.2.1 1 1) / rho p.2 :=
    (ht.mul ((ha.mul hb).add (hc.mul hd))).div hr hrne
  have hw : Continuous fun p : unitInterval × SL2 => 1 / uu (p.1 : ℝ) p.2 :=
    continuous_const.div hu hune
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact har.mul hu
  · exact (har.mul hs).sub (hcr.mul hw)
  · exact hcr.mul hu
  · exact (hcr.mul hs).add (har.mul hw)

/-- The homotopy matrices as elements of SL2. -/
noncomputable def Hel (p : unitInterval × SL2) : SL2 :=
  ⟨Hmat (p.1 : ℝ) p.2, Hmat_det p.1.2.1 p.1.2.2 p.2⟩

lemma continuous_Hel : Continuous Hel :=
  Continuous.subtype_mk continuous_Hmat _

/-- Normalised first column as a point of the circle. -/
noncomputable def fmap (g : SL2) : Circle :=
  ⟨⟨g.1 0 0 / rho g, g.1 1 0 / rho g⟩, by
    have hr := rho_pos g
    have hs := rho_sq g
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [Complex.norm_def, Complex.normSq_mk]
    rw [Real.sqrt_eq_one]
    field_simp
    nlinarith [hs]⟩

lemma continuous_fmap : Continuous fmap := by
  have ha : Continuous fun g : SL2 => g.1 0 0 := by fun_prop
  have hc : Continuous fun g : SL2 => g.1 1 0 := by fun_prop
  have hrne : ∀ g : SL2, rho g ≠ 0 := fun g => (rho_pos g).ne'
  refine Continuous.subtype_mk ?_ _
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((ha.div continuous_rho hrne).prodMk (hc.div continuous_rho hrne))

lemma rot_val (z : Circle) : (rot z).1 =
    !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] := rfl

lemma continuous_rot : Continuous rot := by
  have hre : Continuous fun z : Circle => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun z : Circle => (z : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact hre
  · exact him.neg
  · exact him
  · exact hre

lemma rho_rot (z : Circle) : rho (rot z) = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  unfold rho
  rw [rot_val]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [Real.sqrt_eq_one]
  nlinarith [h]

lemma fmap_rot (z : Circle) : fmap (rot z) = z := by
  have h := rho_rot z
  apply Circle.ext
  apply Complex.ext
  · show (rot z).1 0 0 / rho (rot z) = (z : ℂ).re
    rw [h, rot_val]
    simp
  · show (rot z).1 1 0 / rho (rot z) = (z : ℂ).im
    rw [h, rot_val]
    simp

lemma Hel_zero (g : SL2) : Hel (0, g) = rot (fmap g) := by
  have hr := rho_pos g
  apply Subtype.ext
  show Hmat ((0 : unitInterval) : ℝ) g = (rot (fmap g)).1
  rw [rot_val]
  have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  rw [h0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hmat, uu, fmap]

lemma Hel_one (g : SL2) : Hel (1, g) = g := by
  have hr := rho_pos g
  have hs := rho_sq g
  have hd := det_eq g
  apply Subtype.ext
  show Hmat ((1 : unitInterval) : ℝ) g = g.1
  have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [h1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Hmat, uu] <;> field_simp
  · rw [hs]
    linear_combination (g.1 1 0) * hd
  · rw [hs]
    linear_combination (-(g.1 0 0)) * hd

end OMA.Aux307352

open OMA.Aux307352

theorem OMA.solution : type_of% @OMA.S_mo_307352.main := by
  refine ⟨?_, ?_⟩
  · intro z w
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot_val, Matrix.mul_apply, Fin.sum_univ_two, Circle.coe_mul] <;> ring
  · let rotC : C(Circle, SL2) := ⟨rot, continuous_rot⟩
    let fC : C(SL2, Circle) := ⟨fmap, continuous_fmap⟩
    have hL : fC.comp rotC = ContinuousMap.id Circle := by
      exact ContinuousMap.ext fun z => fmap_rot z
    refine ⟨⟨rotC, fC, ?_, ?_⟩, fun z => rfl⟩
    · rw [hL]
    · exact ⟨{ toFun := Hel
               continuous_toFun := continuous_Hel
               map_zero_left := fun g => Hel_zero g
               map_one_left := fun g => Hel_one g }⟩
