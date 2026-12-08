import OMAStatements.S_mo_404174

open OMA.S_mo_404174

namespace Sol404174

def A1 : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
def A2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
def A3 : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]

def P (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ) * Complex.I, (b : ℂ) + c * Complex.I; -(b : ℂ) + c * Complex.I, -((a : ℂ) * Complex.I)]

lemma P_eq (a b c : ℝ) : P a b c = a • A1 + b • A2 + c • A3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, A1, A2, A3, Complex.real_smul]

lemma isSu2_P (a b c : ℝ) : IsSu2 (P a b c) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.conjTranspose_apply] <;> ring
  · simp [P, Matrix.trace_fin_two]

lemma su2_eq {X : Matrix (Fin 2) (Fin 2) ℂ} (h : IsSu2 X) : ∃ a b c : ℝ, X = P a b c := by
  obtain ⟨h1, h2⟩ := h
  have e00 := congrFun (congrFun h1 0) 0
  have e01 := congrFun (congrFun h1 0) 1
  have e10 := congrFun (congrFun h1 1) 0
  have e11 := congrFun (congrFun h1 1) 1
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at e00 e01 e10 e11
  rw [Matrix.trace_fin_two] at h2
  have r00 : (X 0 0).re = 0 := by
    have := congrArg Complex.re e00
    simp at this
    linarith
  have r11 : X 1 1 = - X 0 0 := by linear_combination h2
  refine ⟨(X 0 0).im, (X 0 1).re, (X 0 1).im, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · apply Complex.ext <;> simp [P, r00]
  · apply Complex.ext <;> simp [P]
  · have a := congrArg Complex.re e01
    have b := congrArg Complex.im e01
    simp at a b
    apply Complex.ext <;> simp [P] <;> linarith
  · change X 1 1 = P _ _ _ 1 1
    rw [r11]
    apply Complex.ext <;> simp [P, r00]

lemma tr_P (a b c a' b' c' : ℝ) :
    -((P a b c * P a' b' c').trace).re = 2 * (a * a' + b * b' + c * c') := by
  simp [P, Matrix.trace_fin_two]
  ring

lemma inv_use {B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)} (hB : AdInv B)
    {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : g ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    {X Y X' Y' : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsSu2 X) (hY : IsSu2 Y)
    (hX' : g * X * star g = X') (hY' : g * Y * star g = Y') : B X' Y' = B X Y := by
  rw [← hX', ← hY']
  exact hB g hg X Y hX hY

lemma mem_su (g : Matrix (Fin 2) (Fin 2) ℂ) (h1 : g * star g = 1) (h2 : g.det = 1) :
    g ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  exact ⟨h1, h2⟩

lemma A1_eq : A1 = P 1 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, A1]

lemma A2_eq : A2 = P 0 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, A2]

lemma A3_eq : A3 = P 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, A3]

lemma isSu2_A1 : IsSu2 A1 := by rw [A1_eq]; exact isSu2_P _ _ _
lemma isSu2_A2 : IsSu2 A2 := by rw [A2_eq]; exact isSu2_P _ _ _
lemma isSu2_A3 : IsSu2 A3 := by rw [A3_eq]; exact isSu2_P _ _ _

lemma off_diag (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (hinv : AdInv B) :
    B A1 A2 = 0 ∧ B A1 A3 = 0 ∧ B A2 A3 = 0 := by
  have g1 : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    apply mem_su
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.det_fin_two]
  have g2 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    apply mem_su
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.det_fin_two]
  have c11 : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) * A1 *
      star (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) = A1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  have c12 : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) * A2 *
      star (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) = -A2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  have c13 : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) * A3 *
      star (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) = -A3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  have c21 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * A2 *
      star (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = A2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  have c23 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * A3 *
      star (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = -A3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  have h12 := inv_use hinv g1 isSu2_A1 isSu2_A2 c11 c12
  have h13 := inv_use hinv g1 isSu2_A1 isSu2_A3 c11 c13
  have h23 := inv_use hinv g2 isSu2_A2 isSu2_A3 c21 c23
  simp only [map_neg] at h12 h13 h23
  refine ⟨by linarith, by linarith, by linarith⟩

lemma gS_mem : (!![(3 / 5 : ℂ), 4 / 5 * Complex.I; 4 / 5 * Complex.I, 3 / 5] :
      Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  apply mem_su
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat, Complex.ext_iff] <;> norm_num
  · simp [Matrix.det_fin_two, Complex.ext_iff]
    norm_num

lemma cS_eq : (!![(3 / 5 : ℂ), 4 / 5 * Complex.I; 4 / 5 * Complex.I, 3 / 5] :
      Matrix (Fin 2) (Fin 2) ℂ) * A1 *
      star (!![(3 / 5 : ℂ), 4 / 5 * Complex.I; 4 / 5 * Complex.I, 3 / 5] :
        Matrix (Fin 2) (Fin 2) ℂ) =
      ((-7 / 25 : ℝ) : ℝ) • A1 + ((24 / 25 : ℝ) : ℝ) • A2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A1, A2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_ofNat, Complex.real_smul, Complex.ext_iff] <;>
    norm_num

lemma diag_eq (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (hinv : AdInv B)
    (hsym : ∀ X Y, B X Y = B Y X) : B A1 A1 = B A2 A2 ∧ B A1 A1 = B A3 A3 := by
  obtain ⟨o12, o13, _⟩ := off_diag B hinv
  have o21 : B A2 A1 = 0 := by rw [hsym]; exact o12
  have o31 : B A3 A1 = 0 := by rw [hsym]; exact o13
  have gR : (!![(3 / 5 : ℂ), 4 / 5; -4 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    apply mem_su
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_ofNat] <;> norm_num
    · simp [Matrix.det_fin_two]
      norm_num
  have cR : (!![(3 / 5 : ℂ), 4 / 5; -4 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℂ) * A1 *
      star (!![(3 / 5 : ℂ), 4 / 5; -4 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℂ) =
      ((-7 / 25 : ℝ) : ℝ) • A1 + ((-24 / 25 : ℝ) : ℝ) • A3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A1, A3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_ofNat, Complex.real_smul, Complex.ext_iff] <;>
      norm_num
  have h1 := inv_use hinv gR isSu2_A1 isSu2_A1 cR cR
  have h2 := inv_use hinv gS_mem isSu2_A1 isSu2_A1 cS_eq cS_eq
  have o13' : B A1 A3 = 0 := o13
  have o12' : B A1 A2 = 0 := o12
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    o13', o31, o12', o21] at h1 h2
  constructor <;> nlinarith [h1, h2]

lemma B_coords (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ))
    (hsym : ∀ X Y, B X Y = B Y X) (hinv : AdInv B) (a b c a' b' c' : ℝ) :
    B (P a b c) (P a' b' c') = B A1 A1 * (a * a' + b * b' + c * c') := by
  obtain ⟨o12, o13, o23⟩ := off_diag B hinv
  obtain ⟨d2, d3⟩ := diag_eq B hinv hsym
  have o21 : B A2 A1 = 0 := by rw [hsym]; exact o12
  have o31 : B A3 A1 = 0 := by rw [hsym]; exact o13
  have o32 : B A3 A2 = 0 := by rw [hsym]; exact o23
  rw [P_eq, P_eq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    o12, o13, o23, o21, o31, o32, ← d2, ← d3]
  ring

lemma trF_sym (X Y : Matrix (Fin 2) (Fin 2) ℂ) : (X * Y).trace = (Y * X).trace :=
  Matrix.trace_mul_comm X Y

noncomputable def trForm : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  LinearMap.mk₂ ℝ (fun X Y => -(X * Y).trace.re)
    (by intros; simp [Matrix.add_mul, Matrix.trace_add]; ring)
    (by intros; simp [Matrix.trace_smul, Complex.real_smul])
    (by intros; simp [Matrix.mul_add, Matrix.trace_add]; ring)
    (by intros; simp [Matrix.trace_smul, Complex.real_smul])

noncomputable def exForm : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  LinearMap.mk₂ ℝ (fun X Y => -(X * Y).trace.re + (X 0 1).re * (Y 0 1).re)
    (by intros; simp [Matrix.add_mul, Matrix.trace_add]; ring)
    (by intros; simp [Matrix.trace_smul, Complex.real_smul]; ring)
    (by intros; simp [Matrix.mul_add, Matrix.trace_add]; ring)
    (by intros; simp [Matrix.trace_smul, Complex.real_smul]; ring)

lemma trForm_apply (X Y : Matrix (Fin 2) (Fin 2) ℂ) : trForm X Y = -(X * Y).trace.re := by
  simp [trForm]

lemma exForm_apply (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    exForm X Y = -(X * Y).trace.re + (X 0 1).re * (Y 0 1).re := by
  simp [exForm]

lemma trForm_inner : IsInner trForm := by
  constructor
  · intro X Y
    rw [trForm_apply, trForm_apply, trF_sym]
  · intro X hX hne
    obtain ⟨a, b, c, rfl⟩ := su2_eq hX
    rw [trForm_apply, tr_P]
    have : (a, b, c) ≠ (0, 0, 0) := by
      intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      apply hne
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P]
    have : 0 < a * a + b * b + c * c := by
      by_contra hle
      push Not at hle
      apply this
      have ha : a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
      have hb : b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
      have hc : c = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
      simp [ha, hb, hc]
    linarith

lemma trForm_inv : AdInv trForm := by
  intro g hg X Y _ _
  have hu : star g * g = 1 := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff'] at hg
    exact hg.1
  rw [trForm_apply, trForm_apply]
  have : g * X * star g * (g * Y * star g) = g * (X * Y) * star g := by
    calc g * X * star g * (g * Y * star g) = g * X * (star g * g) * Y * star g := by
          simp only [Matrix.mul_assoc]
      _ = g * (X * Y) * star g := by rw [hu]; simp [Matrix.mul_assoc]
  rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]

theorem solution_aux :
    (∃ B, IsInner B ∧ ¬ AdInv B) ∧
    (∃ B, IsInner B ∧ AdInv B) ∧
    (∀ B, IsInner B → AdInv B →
      ∃ c : ℝ, 0 < c ∧ ∀ X Y, IsSu2 X → IsSu2 Y → B X Y = c * (-(X * Y).trace.re)) := by
  refine ⟨⟨exForm, ?_, ?_⟩, ⟨trForm, trForm_inner, trForm_inv⟩, ?_⟩
  · constructor
    · intro X Y
      rw [exForm_apply, exForm_apply, trF_sym]
      ring
    · intro X hX hne
      obtain ⟨a, b, c, rfl⟩ := su2_eq hX
      have h0 := trForm_inner.2 _ hX hne
      rw [trForm_apply] at h0
      rw [exForm_apply]
      have : 0 ≤ ((P a b c) 0 1).re * ((P a b c) 0 1).re := mul_self_nonneg _
      linarith
  · intro h
    have h1 := h _ gS_mem A1 A1 isSu2_A1 isSu2_A1
    rw [cS_eq] at h1
    have e1 : (((-7 / 25 : ℝ) • A1 + (24 / 25 : ℝ) • A2 : Matrix (Fin 2) (Fin 2) ℂ)) =
        P (-7 / 25) (24 / 25) 0 := by
      rw [P_eq]; simp
    rw [e1, A1_eq, exForm_apply, exForm_apply, tr_P, tr_P] at h1
    simp [P] at h1
    norm_num at h1
  · intro B ⟨hsym, hpos⟩ hinv
    have hA1 : A1 ≠ 0 := by
      intro h
      have := congrFun (congrFun h 0) 0
      simp [A1] at this
    have hp := hpos A1 isSu2_A1 hA1
    refine ⟨B A1 A1 / 2, by linarith, ?_⟩
    intro X Y hX hY
    obtain ⟨a, b, c, rfl⟩ := su2_eq hX
    obtain ⟨a', b', c', rfl⟩ := su2_eq hY
    rw [B_coords B hsym hinv, tr_P]
    ring

end Sol404174

theorem OMA.solution : type_of% @OMA.S_mo_404174.main := Sol404174.solution_aux
