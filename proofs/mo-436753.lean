import OMAStatements.S_mo_436753

-- Problem: Regular $n$-gon with diagonals: bounds on area of largest cell?
-- Upstream: formal-conjectures statements/mo-436753.lean:0 (declaration OMA.S_mo_436753.main)
-- Credit: @indexasuna
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set Filter
open scoped BigOperators Topology Pointwise

namespace OMA.P_mo_436753

open OMA.S_mo_436753

/-! ## Section 1: Elementary Real, Trig, Cross-Product, and Volume Helpers -/

@[simp] lemma exp_I_re (θ : ℝ) : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

@[simp] lemma exp_I_im (θ : ℝ) : (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

@[simp] lemma exp_I_norm (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- 2D cross product (signed area determinant) on `ℂ`. -/
def cross (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- 2D dot product on `ℂ`. -/
def dotC (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

lemma cross_self (a : ℂ) : cross a a = 0 := by
  unfold cross; ring

lemma cross_comm (a b : ℂ) : cross b a = -cross a b := by
  unfold cross; ring

lemma cross_add_left (a b c : ℂ) : cross (a + b) c = cross a c + cross b c := by
  unfold cross; simp; ring

lemma cross_add_right (a b c : ℂ) : cross a (b + c) = cross a b + cross a c := by
  unfold cross; simp; ring

lemma cross_sub_left (a b c : ℂ) : cross (a - b) c = cross a c - cross b c := by
  unfold cross; simp; ring

lemma cross_sub_right (a b c : ℂ) : cross a (b - c) = cross a b - cross a c := by
  unfold cross; simp; ring

lemma cross_smul_left (t : ℝ) (a b : ℂ) : cross (t • a) b = t * cross a b := by
  unfold cross; simp; ring

lemma cross_smul_right (t : ℝ) (a b : ℂ) : cross a (t • b) = t * cross a b := by
  unfold cross; simp; ring

lemma cross_mul_identity (e₁ e₂ h₁ h₂ : ℂ) :
    cross e₁ e₂ * cross h₁ h₂ =
      cross h₁ e₁ * cross h₂ e₂ - cross h₂ e₁ * cross h₁ e₂ := by
  unfold cross; ring

lemma abs_cross_le_mul_norm (a b : ℂ) : |cross a b| ≤ ‖a‖ * ‖b‖ := by
  have hsq : cross a b ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    unfold cross
    nlinarith [sq_nonneg (a.re * b.re + a.im * b.im)]
  have hnn : 0 ≤ ‖a‖ * ‖b‖ := by positivity
  nlinarith [sq_abs (cross a b), abs_nonneg (cross a b)]

lemma abs_dotC_le_mul_norm (a b : ℂ) : |dotC a b| ≤ ‖a‖ * ‖b‖ := by
  have hsq : dotC a b ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    unfold dotC
    nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
  have hnn : 0 ≤ ‖a‖ * ‖b‖ := by positivity
  nlinarith [sq_abs (dotC a b), abs_nonneg (dotC a b)]

lemma norm_sq_eq_dotC (a : ℂ) : ‖a‖ ^ 2 = dotC a a := by
  rw [Complex.sq_norm, Complex.normSq_apply]; unfold dotC; ring

lemma sin_ge_half_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    x / 2 ≤ Real.sin x := by
  have h := Real.mul_le_sin hx0 hx1
  have hpi : Real.pi < 4 := by linarith [Real.pi_lt_four]
  have h1 : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
  nlinarith

lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul' (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at this
    nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
  rw [h1]
  have hs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sin (x / 2)), sq_abs (x / 2), abs_nonneg (Real.sin (x / 2)),
      abs_nonneg (x / 2)]
  nlinarith

lemma one_sub_cos_ge_eighth_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi) :
    x ^ 2 / 8 ≤ 1 - Real.cos x := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul' (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at this
    nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
  rw [h1]
  have hs : x / 4 ≤ Real.sin (x / 2) := by
    have := sin_ge_half_mul (by linarith : 0 ≤ x / 2) (by linarith : x / 2 ≤ Real.pi / 2)
    linarith
  nlinarith

lemma volume_affine_box_le (a v w : ℂ) {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    volume ((fun p : ℝ × ℝ => a + p.1 • v + p.2 • w) '' (Icc (-L₁) L₁ ×ˢ Icc (-L₂) L₂)) ≤
      ENNReal.ofReal (4 * L₁ * L₂ * |cross v w|) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 * v.re + p.2 * w.re, p.1 * v.im + p.2 * w.im)
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun r x => by ext <;> simp <;> ring }
  have hdet : LinearMap.det L = cross v w := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ) L, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, L, cross]; ring
  let f : (ℝ × ℝ) → ℂ := fun p => a + p.1 • v + p.2 • w
  let S : Set (ℝ × ℝ) := Icc (-L₁) L₁ ×ˢ Icc (-L₂) L₂
  have hvolS : volume S = ENNReal.ofReal (4 * L₁ * L₂) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have hmp : MeasurePreserving Complex.measurableEquivRealProd volume volume :=
    Complex.volume_preserving_equiv_real_prod
  let a' : ℝ × ℝ := Complex.measurableEquivRealProd a
  have hpre : Complex.measurableEquivRealProd '' (f '' S) =
      (fun q : ℝ × ℝ => (-a') + q) ⁻¹' (L '' S) := by
    ext q
    simp only [mem_image, mem_preimage, f, L, a', Complex.measurableEquivRealProd_apply]
    constructor
    · rintro ⟨z, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      ext <;> simp <;> ring
    · rintro ⟨p, hp, hq⟩
      refine ⟨a + p.1 • v + p.2 • w, ⟨p, hp, rfl⟩, ?_⟩
      have h1 : p.1 * v.re + p.2 * w.re = -a.re + q.1 := by
        simpa using congrArg Prod.fst hq
      have h2 : p.1 * v.im + p.2 * w.im = -a.im + q.2 := by
        simpa using congrArg Prod.snd hq
      ext <;> simp <;> linarith
  have hvol_eq : volume (f '' S) = volume (L '' S) := by
    have h1 := hmp.measure_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (s := Complex.measurableEquivRealProd '' (f '' S))
    rw [Set.preimage_image_eq _ Complex.measurableEquivRealProd.injective] at h1
    rw [h1, hpre, measure_preimage_add]
  rw [hvol_eq, Measure.addHaar_image_linearMap volume L S, hdet, hvolS]
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  exact le_of_eq (by congr 1; ring)

lemma volume_affine_open_box_ge (a v w : ℂ) {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    ENNReal.ofReal (L₁ * L₂ * |cross v w|) ≤
      volume ((fun p : ℝ × ℝ => a + p.1 • v + p.2 • w) '' (Ioo 0 L₁ ×ˢ Ioo 0 L₂)) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 * v.re + p.2 * w.re, p.1 * v.im + p.2 * w.im)
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun r x => by ext <;> simp <;> ring }
  have hdet : LinearMap.det L = cross v w := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ) L, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, L, cross]; ring
  let f : (ℝ × ℝ) → ℂ := fun p => a + p.1 • v + p.2 • w
  let S : Set (ℝ × ℝ) := Ioo 0 L₁ ×ˢ Ioo 0 L₂
  have hvolS : volume S = ENNReal.ofReal (L₁ * L₂) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    rw [← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have hmp : MeasurePreserving Complex.measurableEquivRealProd volume volume :=
    Complex.volume_preserving_equiv_real_prod
  let a' : ℝ × ℝ := Complex.measurableEquivRealProd a
  have hpre : Complex.measurableEquivRealProd '' (f '' S) =
      (fun q : ℝ × ℝ => (-a') + q) ⁻¹' (L '' S) := by
    ext q
    simp only [mem_image, mem_preimage, f, L, a', Complex.measurableEquivRealProd_apply]
    constructor
    · rintro ⟨z, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      ext <;> simp <;> ring
    · rintro ⟨p, hp, hq⟩
      refine ⟨a + p.1 • v + p.2 • w, ⟨p, hp, rfl⟩, ?_⟩
      have h1 : p.1 * v.re + p.2 * w.re = -a.re + q.1 := by
        simpa using congrArg Prod.fst hq
      have h2 : p.1 * v.im + p.2 * w.im = -a.im + q.2 := by
        simpa using congrArg Prod.snd hq
      ext <;> simp <;> linarith
  have hvol_eq : volume (f '' S) = volume (L '' S) := by
    have h1 := hmp.measure_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (s := Complex.measurableEquivRealProd '' (f '' S))
    rw [Set.preimage_image_eq _ Complex.measurableEquivRealProd.injective] at h1
    rw [h1, hpre, measure_preimage_add]
  rw [hvol_eq, Measure.addHaar_image_linearMap volume L S, hdet, hvolS]
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  exact le_of_eq (by congr 1; ring)

lemma volume_strip_inter_le {K : Set ℂ} {e₁ e₂ : ℂ} {a₁ a₂ b₁ b₂ : ℝ}
    (he : cross e₁ e₂ ≠ 0) (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (h1 : ∀ z ∈ K, dotC z e₁ ∈ Icc a₁ b₁)
    (h2 : ∀ z ∈ K, dotC z e₂ ∈ Icc a₂ b₂) :
    volume K ≤ ENNReal.ofReal ((b₁ - a₁) * (b₂ - a₂) / |cross e₁ e₂|) := by
  let d := cross e₁ e₂
  have hd : d ≠ 0 := he
  let v₁ : ℂ := ⟨e₂.im / d, -e₂.re / d⟩
  let v₂ : ℂ := ⟨-e₁.im / d, e₁.re / d⟩
  let c₀ : ℂ := ((a₁ + b₁) / 2) • v₁ + ((a₂ + b₂) / 2) • v₂
  let L₁ : ℝ := (b₁ - a₁) / 2
  let L₂ : ℝ := (b₂ - a₂) / 2
  have hsub : K ⊆ (fun p : ℝ × ℝ => c₀ + p.1 • v₁ + p.2 • v₂) '' (Icc (-L₁) L₁ ×ˢ Icc (-L₂) L₂) := by
    intro z hz
    refine ⟨(dotC z e₁ - (a₁ + b₁) / 2, dotC z e₂ - (a₂ + b₂) / 2), ?_, ?_⟩
    · constructor
      · have := h1 z hz; simp only [mem_Icc, L₁] at this ⊢; constructor <;> linarith
      · have := h2 z hz; simp only [mem_Icc, L₂] at this ⊢; constructor <;> linarith
    · apply Complex.ext
      · simp only [c₀, v₁, v₂, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, dotC]
        field_simp [hd]
        simp only [d, cross]; ring
      · simp only [c₀, v₁, v₂, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, dotC]
        field_simp [hd]
        simp only [d, cross]; ring
  have hcv : cross v₁ v₂ = 1 / d := by
    unfold cross v₁ v₂
    field_simp [hd]
    simp only [d, cross]; ring
  calc volume K
      ≤ volume ((fun p : ℝ × ℝ => c₀ + p.1 • v₁ + p.2 • v₂) '' (Icc (-L₁) L₁ ×ˢ Icc (-L₂) L₂)) :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal (4 * L₁ * L₂ * |cross v₁ v₂|) :=
        volume_affine_box_le c₀ v₁ v₂ (by simp only [L₁]; linarith) (by simp only [L₂]; linarith)
    _ = ENNReal.ofReal ((b₁ - a₁) * (b₂ - a₂) / |cross e₁ e₂|) := by
        rw [hcv, abs_div, abs_one]
        congr 1; simp only [L₁, L₂, d]; ring

/-! ## Section 2: Unit-Circle Regular n-gon, Rescaling, and Rotation Symmetry -/

noncomputable def R (n : ℕ) : ℝ := 1 / (2 * Real.sin (Real.pi / n))

noncomputable def uVert (n k : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ))

def uPoly (n : ℕ) : Set ℂ :=
  convexHull ℝ (Set.range fun k : Fin n => uVert n k)

def uCut (n : ℕ) : Set ℂ :=
  interior (uPoly n) \ ⋃ i : Fin n, ⋃ j : Fin n, segment ℝ (uVert n i) (uVert n j)

lemma R_pos {n : ℕ} (hn : 4 ≤ n) : 0 < R n := by
  unfold R
  have h1 : 0 < Real.pi / n := div_pos Real.pi_pos (by positivity)
  have h2 : Real.pi / n < Real.pi := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n)]
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    nlinarith [Real.pi_pos]
  exact div_pos one_pos (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi h1 h2))

lemma R_le_n {n : ℕ} (hn : 4 ≤ n) : R n ≤ n := by
  unfold R
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi_n : Real.pi / n ≤ Real.pi / 2 := by
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have hsin : Real.pi / n / 2 ≤ Real.sin (Real.pi / n) :=
    sin_ge_half_mul (div_nonneg Real.pi_pos.le (by linarith)) hpi_n
  have hsin_pos : 0 < Real.sin (Real.pi / n) := by
    have : 0 < Real.pi / n / 2 := by positivity
    linarith
  rw [div_le_iff₀ (mul_pos two_pos hsin_pos)]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith [mul_div_cancel₀ Real.pi (by linarith : (n : ℝ) ≠ 0)]

lemma R_ge_div {n : ℕ} (hn : 4 ≤ n) : (n : ℝ) / (2 * Real.pi) ≤ R n := by
  unfold R
  have hnR : (0 : ℝ) < n := by positivity
  have hsin_le : Real.sin (Real.pi / n) ≤ Real.pi / n :=
    Real.sin_le (div_nonneg Real.pi_pos.le hnR.le)
  have hsin_pos : 0 < Real.sin (Real.pi / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hnR)
    rw [div_lt_iff₀ hnR]
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    nlinarith [Real.pi_pos]
  rw [div_le_div_iff₀ (mul_pos two_pos Real.pi_pos) (mul_pos two_pos hsin_pos)]
  nlinarith [mul_div_cancel₀ Real.pi hnR.ne']

lemma uVert_norm (n k : ℕ) : ‖uVert n k‖ = 1 := by
  unfold uVert
  have h : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ) =
      ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma uVert_eq_exp_I (n k : ℕ) :
    uVert n k = Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
  unfold uVert; congr 1; push_cast; ring

lemma uVert_mod {n : ℕ} (hn : 0 < n) (k : ℕ) : uVert n (k % n) = uVert n k := by
  let q : ℕ := k / n
  rw [uVert_eq_exp_I, uVert_eq_exp_I, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(q : ℤ), ?_⟩
  have h1 : k % n + n * q = k := by rw [add_comm]; exact Nat.div_add_mod k n
  have hC : ((k % n : ℕ) : ℂ) + (n : ℂ) * (q : ℂ) = (k : ℂ) := by exact_mod_cast h1
  have hsub : ((k % n : ℕ) : ℂ) = (k : ℂ) - (n : ℂ) * (q : ℂ) := by linear_combination hC
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast; rw [hsub]; field_simp [hnC]; ring

lemma uVert_emod {n : ℕ} (hn : 0 < n) (m : ℤ) :
    uVert n ((m % (n : ℤ)).toNat) = Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / n : ℝ) : ℂ)) := by
  let q : ℤ := m / (n : ℤ)
  rw [uVert_eq_exp_I, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-q, ?_⟩
  have hk_eq : (((m % (n : ℤ)).toNat : ℕ) : ℤ) = m % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hdiv : (((m % (n : ℤ)).toNat : ℕ) : ℤ) + (n : ℤ) * q = m := by
    rw [hk_eq]; exact Int.emod_add_mul_ediv m n
  have hC : (((m % (n : ℤ)).toNat : ℕ) : ℂ) + (n : ℂ) * (q : ℂ) = (m : ℂ) := by
    exact_mod_cast hdiv
  have hsub : (((m % (n : ℤ)).toNat : ℕ) : ℂ) = (m : ℂ) - (n : ℂ) * (q : ℂ) := by
    linear_combination hC
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast; rw [hsub]; field_simp [hnC]; ring

lemma vertex_eq_R_smul (n k : ℕ) : vertex n k = (R n) • uVert n k := by
  unfold vertex R uVert
  rw [Complex.real_smul]

lemma uVert_injective {n : ℕ} (hn : 0 < n) : Function.Injective (fun k : Fin n => uVert n k) := by
  intro i j hij
  dsimp only at hij
  rw [uVert_eq_exp_I, uVert_eq_exp_I, Complex.exp_eq_exp_iff_exists_int] at hij
  rcases hij with ⟨m, hm⟩
  have hre : 2 * Real.pi * (i.val : ℝ) / n = 2 * Real.pi * (j.val : ℝ) / n + m * (2 * Real.pi) := by
    have := congrArg Complex.im hm
    simp [Complex.add_im, Complex.mul_im] at this
    linarith
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hsub : ((i.val : ℝ) - (j.val : ℝ)) / n = m := by
    have : 2 * Real.pi * (((i.val : ℝ) - (j.val : ℝ)) / n) = 2 * Real.pi * m := by
      field_simp [hnR] at hre ⊢; linarith
    exact mul_left_cancel₀ h2pi this
  have hdiff : (i.val : ℤ) - (j.val : ℤ) = m * n := by
    have h1 : ((i.val : ℝ) - (j.val : ℝ)) = (m : ℝ) * (n : ℝ) := by
      rwa [div_eq_iff hnR] at hsub
    exact_mod_cast h1
  have hi : (i.val : ℤ) < n := by exact_mod_cast i.isLt
  have hj : (j.val : ℤ) < n := by exact_mod_cast j.isLt
  have hm0 : m = 0 := by nlinarith
  rw [hm0, zero_mul] at hdiff
  have : i.val = j.val := by omega
  exact Fin.ext this

lemma uPoly_subset_closedBall (n : ℕ) : uPoly n ⊆ Metric.closedBall 0 1 := by
  apply convexHull_min _ (convex_closedBall 0 1)
  rintro _ ⟨k, rfl⟩
  simp [Metric.mem_closedBall, dist_zero_right, uVert_norm]

lemma interior_uPoly_subset_ball (n : ℕ) : interior (uPoly n) ⊆ Metric.ball 0 1 := by
  intro z hz
  have hsub : interior (uPoly n) ⊆ interior (Metric.closedBall (0 : ℂ) 1) :=
    interior_mono (uPoly_subset_closedBall n)
  have h2 := hsub hz
  rwa [interior_closedBall (0 : ℂ) one_ne_zero] at h2

lemma uCut_norm_lt_one {n : ℕ} {z : ℂ} (hz : z ∈ uCut n) : ‖z‖ < 1 := by
  have := interior_uPoly_subset_ball n hz.1
  simpa [Metric.mem_ball, dist_zero_right] using this

/-- Rescaling homeomorphism `z ↦ R n • z` maps `uCut n` to `cutRegion n`. -/
lemma image_R_smul_uCut {n : ℕ} (hn : 4 ≤ n) :
    (fun z : ℂ => R n • z) '' uCut n = cutRegion n := by
  have hR : R n ≠ 0 := (R_pos hn).ne'
  let e : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero (R n) hR
  have hpoly : e '' uPoly n = convexHull ℝ (Set.range fun k : Fin n => vertex n k) := by
    change ((R n • ·) '' convexHull ℝ _) = _
    have hlin : (fun z : ℂ => R n • z) = (LinearMap.lsmul ℝ ℂ (R n)) := rfl
    rw [hlin, LinearMap.image_convexHull]
    congr 1; ext z; simp [vertex_eq_R_smul]
  have hint : e '' interior (uPoly n) = interior (convexHull ℝ (Set.range fun k : Fin n => vertex n k)) := by
    rw [e.image_interior, hpoly]
  have hseg : e '' (⋃ i : Fin n, ⋃ j : Fin n, segment ℝ (uVert n i) (uVert n j)) =
      ⋃ i : Fin n, ⋃ j : Fin n, segment ℝ (vertex n i) (vertex n j) := by
    simp only [image_iUnion]
    refine iUnion_congr fun i => iUnion_congr fun j => ?_
    have hlin : (fun z : ℂ => R n • z) = (LinearMap.lsmul ℝ ℂ (R n)).toAffineMap := rfl
    change (fun z : ℂ => R n • z) '' segment ℝ (uVert n i) (uVert n j) = _
    rw [hlin, image_segment]
    simp [vertex_eq_R_smul]
  change e '' (interior (uPoly n) \ ⋃ i : Fin n, ⋃ j : Fin n, segment ℝ (uVert n i) (uVert n j)) = _
  rw [image_sdiff e.injective, hint, hseg]
  rfl

lemma volume_R_smul {n : ℕ} (hn : 4 ≤ n) (S : Set ℂ) :
    volume ((fun z : ℂ => R n • z) '' S) = ENNReal.ofReal ((R n) ^ 2) * volume S := by
  have hR : 0 ≤ R n := (R_pos hn).le
  have h1 : (fun z : ℂ => R n • z) '' S = R n • S := rfl
  rw [h1, Measure.addHaar_smul volume (R n) S, Complex.finrank_real_complex]
  simp [abs_of_nonneg hR]

/-- Unit-circle non-centre cell areas. -/
def uNonCentreCellAreas (n : ℕ) : Set ℝ :=
  {A : ℝ | ∃ x ∈ uCut n, (0 : ℂ) ∉ connectedComponentIn (uCut n) x ∧
    A = (volume (connectedComponentIn (uCut n) x)).toReal}

lemma nonCentreCellAreas_eq_rescale {n : ℕ} (hn : 4 ≤ n) :
    nonCentreCellAreas n = (fun A => (R n) ^ 2 * A) '' uNonCentreCellAreas n := by
  have hRpos : 0 < R n := R_pos hn
  let e : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero (R n) hRpos.ne'
  have heCut : e '' uCut n = cutRegion n := image_R_smul_uCut hn
  have hcomp : ∀ x ∈ uCut n, e '' connectedComponentIn (uCut n) x =
      connectedComponentIn (cutRegion n) (e x) := by
    intro x hx
    rw [← heCut]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 : IsConnected (e '' connectedComponentIn (uCut n) x) :=
        (isConnected_connectedComponentIn_iff.mpr hx).image e e.continuous.continuousOn
      have h2 : e '' connectedComponentIn (uCut n) x ⊆ e '' uCut n :=
        image_mono (connectedComponentIn_subset _ _)
      have h3 : e x ∈ e '' connectedComponentIn (uCut n) x :=
        mem_image_of_mem e (mem_connectedComponentIn hx)
      exact h1.isPreconnected.subset_connectedComponentIn h3 h2 (mem_image_of_mem e hz)
    · intro hy
      have hy_in : y ∈ e '' uCut n := connectedComponentIn_subset _ _ hy
      rcases hy_in with ⟨z, hz, rfl⟩
      refine ⟨z, ?_, rfl⟩
      have h1 : IsConnected (e.symm '' connectedComponentIn (e '' uCut n) (e x)) :=
        (isConnected_connectedComponentIn_iff.mpr (mem_image_of_mem e hx)).image
          e.symm e.symm.continuous.continuousOn
      have h2 : e.symm '' connectedComponentIn (e '' uCut n) (e x) ⊆ uCut n := by
        rintro _ ⟨w, hw, rfl⟩
        rcases connectedComponentIn_subset _ _ hw with ⟨u, hu, rfl⟩
        simpa using hu
      have h3 : x ∈ e.symm '' connectedComponentIn (e '' uCut n) (e x) :=
        ⟨e x, mem_connectedComponentIn (mem_image_of_mem e hx), by simp⟩
      exact h1.isPreconnected.subset_connectedComponentIn h3 h2 ⟨e z, hy, by simp⟩
  ext A
  constructor
  · rintro ⟨y, hy, h0, rfl⟩
    have hy' : y ∈ e '' uCut n := heCut.symm ▸ hy
    rcases hy' with ⟨x, hx, rfl⟩
    refine ⟨(volume (connectedComponentIn (uCut n) x)).toReal, ⟨x, hx, ?_, rfl⟩, ?_⟩
    · intro h0x
      apply h0
      rw [← hcomp x hx]
      exact ⟨0, h0x, by simp [e]⟩
    · rw [← hcomp x hx]
      change (R n) ^ 2 * (volume (connectedComponentIn (uCut n) x)).toReal =
        (volume ((fun z : ℂ => R n • z) '' connectedComponentIn (uCut n) x)).toReal
      rw [volume_R_smul hn, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  · rintro ⟨B, ⟨x, hx, h0, rfl⟩, rfl⟩
    refine ⟨e x, heCut ▸ mem_image_of_mem e hx, ?_, ?_⟩
    · intro h0'
      rw [← hcomp x hx] at h0'
      rcases h0' with ⟨z, hz, hze⟩
      have hz0 : z = 0 := by
        have : R n • z = 0 := hze
        simpa [smul_eq_zero, hRpos.ne'] using this
      exact h0 (hz0 ▸ hz)
    · rw [← hcomp x hx]
      change (R n) ^ 2 * (volume (connectedComponentIn (uCut n) x)).toReal =
        (volume ((fun z : ℂ => R n • z) '' connectedComponentIn (uCut n) x)).toReal
      rw [volume_R_smul hn, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-! ## Section 3: Exact Cell Structure, Finiteness, and Lower Bound -/

/-- A point in the open unit disk lies on the line through two distinct unit-circle points
iff it lies on the segment between them. -/
lemma mem_segment_of_cross_eq_zero {u v z : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) (hz : ‖z‖ < 1) (hcr : cross (v - u) (z - u) = 0) :
    z ∈ segment ℝ u v := by
  have huv_ne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hnorm_pos : 0 < ‖v - u‖ ^ 2 := by positivity
  let D : ℝ := ‖v - u‖ ^ 2
  have hD_ne : D ≠ 0 := hnorm_pos.ne'
  let t : ℝ := dotC (z - u) (v - u) / D
  have hzeq : z - u = t • (v - u) := by
    have hcr' : (v - u).re * (z - u).im = (v - u).im * (z - u).re := by
      unfold cross at hcr; linarith
    have hD_eq : D = (v - u).re * (v - u).re + (v - u).im * (v - u).im := by
      simp only [D, Complex.sq_norm, Complex.normSq_apply]
    apply Complex.ext
    · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, t, dotC]
      field_simp [hD_ne]; rw [hD_eq]; linear_combination -(v - u).im * hcr'
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, t, dotC]
      field_simp [hD_ne]; rw [hD_eq]; linear_combination (v - u).re * hcr'
  have hzeq' : z = (1 - t) • u + t • v := by
    have : z = u + t • (v - u) := by rw [← hzeq]; ring
    rw [this, smul_sub, sub_smul, one_smul]; abel
  have hnorm_z : ‖z‖ ^ 2 = 1 - t * (1 - t) * ‖v - u‖ ^ 2 := by
    rw [hzeq', norm_sq_eq_dotC]
    have hu1 : dotC u u = 1 := by rw [← norm_sq_eq_dotC, hu]; norm_num
    have hv1 : dotC v v = 1 := by rw [← norm_sq_eq_dotC, hv]; norm_num
    have hvu : ‖v - u‖ ^ 2 = 2 - 2 * dotC u v := by
      rw [norm_sq_eq_dotC]
      unfold dotC at hu1 hv1 ⊢
      simp only [Complex.sub_re, Complex.sub_im]
      linear_combination hu1 + hv1
    rw [hvu]
    unfold dotC at hu1 hv1 ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination (1 - t) ^ 2 * hu1 + t ^ 2 * hv1
  have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have ht_prod : 0 < t * (1 - t) := by nlinarith
  have ht0 : 0 ≤ t := by nlinarith
  have ht1 : t ≤ 1 := by nlinarith
  exact ⟨1 - t, t, by linarith, ht0, by ring, hzeq'.symm⟩

lemma cross_eq_zero_of_mem_segment {u v z : ℂ} (hz : z ∈ segment ℝ u v) :
    cross (v - u) (z - u) = 0 := by
  rcases hz with ⟨a, b, _, _, hab, rfl⟩
  have h : a • u + b • v - u = b • (v - u) := by
    have ha : a = 1 - b := by linarith
    rw [ha, sub_smul, one_smul, smul_sub]; abel
  rw [h, cross_smul_right, cross_self, mul_zero]

lemma mem_uCut_iff {n : ℕ} (hn : 0 < n) {z : ℂ} :
    z ∈ uCut n ↔ z ∈ interior (uPoly n) ∧
      ∀ i j : Fin n, i ≠ j → cross (uVert n j - uVert n i) (z - uVert n i) ≠ 0 := by
  constructor
  · rintro ⟨hzint, hnot⟩
    refine ⟨hzint, fun i j hij hcr => hnot ?_⟩
    have hznorm : ‖z‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using interior_uPoly_subset_ball n hzint
    have hne : uVert n i ≠ uVert n j := fun h => hij (uVert_injective hn h)
    have hmem := mem_segment_of_cross_eq_zero (uVert_norm n i) (uVert_norm n j) hne hznorm hcr
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, hmem⟩⟩
  · rintro ⟨hzint, hcr⟩
    refine ⟨hzint, fun hmem => ?_⟩
    rcases mem_iUnion.mp hmem with ⟨i, hi⟩
    rcases mem_iUnion.mp hi with ⟨j, hj⟩
    by_cases hij : i = j
    · subst hij
      rw [segment_same] at hj
      have hzn : ‖z‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using interior_uPoly_subset_ball n hzint
      rw [mem_singleton_iff.mp hj, uVert_norm] at hzn
      linarith
    · exact hcr i j hij (cross_eq_zero_of_mem_segment hj)

/-- The sign-pattern cell of `x ∈ uCut n`. -/
def uCell (n : ℕ) (x : ℂ) : Set ℂ :=
  {z ∈ interior (uPoly n) | ∀ i j : Fin n, i ≠ j →
    (0 < cross (uVert n j - uVert n i) (x - uVert n i) →
      0 < cross (uVert n j - uVert n i) (z - uVert n i)) ∧
    (cross (uVert n j - uVert n i) (x - uVert n i) < 0 →
      cross (uVert n j - uVert n i) (z - uVert n i) < 0)}

lemma uCell_convex (n : ℕ) (x : ℂ) : Convex ℝ (uCell n x) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  refine ⟨(convex_convexHull ℝ _).interior hz₁.1 hz₂.1 ha hb hab, fun i j hij => ?_⟩
  have hlin : cross (uVert n j - uVert n i) (a • z₁ + b • z₂ - uVert n i) =
      a * cross (uVert n j - uVert n i) (z₁ - uVert n i) +
      b * cross (uVert n j - uVert n i) (z₂ - uVert n i) := by
    have : a • z₁ + b • z₂ - uVert n i = a • (z₁ - uVert n i) + b • (z₂ - uVert n i) := by
      rw [smul_sub, smul_sub]
      calc a • z₁ + b • z₂ - uVert n i
          = a • z₁ + b • z₂ - (a + b) • uVert n i := by rw [hab, one_smul]
        _ = a • z₁ - a • uVert n i + (b • z₂ - b • uVert n i) := by rw [add_smul]; abel
    rw [this, cross_add_right, cross_smul_right, cross_smul_right]
  rw [hlin]
  constructor
  · intro hpos
    have h1 := (hz₁.2 i j hij).1 hpos
    have h2 := (hz₂.2 i j hij).1 hpos
    by_cases ha0 : a = 0
    · rw [ha0, zero_mul, zero_add]; have : b = 1 := by linarith
      rw [this, one_mul]; exact h2
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  · intro hneg
    have h1 := (hz₁.2 i j hij).2 hneg
    have h2 := (hz₂.2 i j hij).2 hneg
    by_cases ha0 : a = 0
    · rw [ha0, zero_mul, zero_add]; have : b = 1 := by linarith
      rw [this, one_mul]; exact h2
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith

lemma uCell_isOpen (n : ℕ) (x : ℂ) : IsOpen (uCell n x) := by
  have heq : uCell n x = interior (uPoly n) ∩
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j),
        ({z | 0 < cross (uVert n j - uVert n i) (x - uVert n i) →
              0 < cross (uVert n j - uVert n i) (z - uVert n i)} ∩
         {z | cross (uVert n j - uVert n i) (x - uVert n i) < 0 →
              cross (uVert n j - uVert n i) (z - uVert n i) < 0}) := by
    ext z; simp [uCell]
  rw [heq]
  refine isOpen_interior.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => IsOpen.inter ?_ ?_)
  · by_cases h : 0 < cross (uVert n j - uVert n i) (x - uVert n i)
    · simp only [h, true_imp_iff]
      exact isOpen_lt continuous_const (by unfold cross; fun_prop)
    · simp [h]
  · by_cases h : cross (uVert n j - uVert n i) (x - uVert n i) < 0
    · simp only [h, true_imp_iff]
      exact isOpen_lt (by unfold cross; fun_prop) continuous_const
    · simp [h]

lemma uCell_subset_uCut {n : ℕ} (hn : 0 < n) {x : ℂ} (hx : x ∈ uCut n) :
    uCell n x ⊆ uCut n := by
  intro z hz
  rw [mem_uCut_iff hn] at hx ⊢
  refine ⟨hz.1, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne (hx.2 i j hij) with hneg | hpos
  · exact ((hz.2 i j hij).2 hneg).ne
  · exact ((hz.2 i j hij).1 hpos).ne'

lemma connectedComponentIn_uCut_eq_uCell {n : ℕ} (hn : 0 < n) {x : ℂ} (hx : x ∈ uCut n) :
    connectedComponentIn (uCut n) x = uCell n x := by
  have hx_mem : x ∈ uCell n x := ⟨hx.1, fun _ _ _ => ⟨id, id⟩⟩
  apply Subset.antisymm
  · -- Show uCell n x is clopen in uCut n, hence contains connectedComponentIn (uCut n) x
    intro z hz
    have hx_orig := hx
    have hconn := isConnected_connectedComponentIn_iff.mpr hx
    have hz_in : z ∈ uCut n := connectedComponentIn_subset _ _ hz
    rw [mem_uCut_iff hn] at hx hz_in
    refine ⟨hz_in.1, fun i j hij => ?_⟩
    have hcont : Continuous (fun w : ℂ => cross (uVert n j - uVert n i) (w - uVert n i)) := by
      unfold cross; fun_prop
    have hne0 : ∀ w ∈ connectedComponentIn (uCut n) x,
        cross (uVert n j - uVert n i) (w - uVert n i) ≠ 0 :=
      fun w hw => ((mem_uCut_iff hn).mp (connectedComponentIn_subset _ _ hw)).2 i j hij
    have hpreconn : IsPreconnected ((fun w => cross (uVert n j - uVert n i) (w - uVert n i)) ''
        connectedComponentIn (uCut n) x) :=
      hconn.isPreconnected.image _ hcont.continuousOn
    have hx_img : cross (uVert n j - uVert n i) (x - uVert n i) ∈
        (fun w => cross (uVert n j - uVert n i) (w - uVert n i)) ''
          connectedComponentIn (uCut n) x :=
      mem_image_of_mem (fun w => cross (uVert n j - uVert n i) (w - uVert n i))
        (mem_connectedComponentIn hx_orig)
    have hz_img : cross (uVert n j - uVert n i) (z - uVert n i) ∈
        (fun w => cross (uVert n j - uVert n i) (w - uVert n i)) ''
          connectedComponentIn (uCut n) x :=
      mem_image_of_mem (fun w => cross (uVert n j - uVert n i) (w - uVert n i)) hz
    constructor
    · intro hpos
      by_contra hle
      push_neg at hle
      have h0 : (0 : ℝ) ∈ (fun w => cross (uVert n j - uVert n i) (w - uVert n i)) ''
          connectedComponentIn (uCut n) x :=
        hpreconn.Icc_subset hz_img hx_img ⟨hle, hpos.le⟩
      rcases h0 with ⟨w, hw, hw0⟩
      exact hne0 w hw hw0
    · intro hneg
      by_contra hge
      push_neg at hge
      have h0 : (0 : ℝ) ∈ (fun w => cross (uVert n j - uVert n i) (w - uVert n i)) ''
          connectedComponentIn (uCut n) x :=
        hpreconn.Icc_subset hx_img hz_img ⟨hneg.le, hge⟩
      rcases h0 with ⟨w, hw, hw0⟩
      exact hne0 w hw hw0
  · exact ((uCell_convex n x).isPreconnected.subset_connectedComponentIn hx_mem
      (uCell_subset_uCut hn hx))

lemma uNonCentreCellAreas_finite {n : ℕ} (hn : 0 < n) : (uNonCentreCellAreas n).Finite := by
  classical
  let sig : ℂ → (Fin n × Fin n → Bool) :=
    fun x p => decide (0 < cross (uVert n p.2 - uVert n p.1) (x - uVert n p.1))
  have hsig_eq : ∀ x ∈ uCut n, ∀ y ∈ uCut n, sig x = sig y → uCell n x = uCell n y := by
    intro x hx y hy hxy
    rw [mem_uCut_iff hn] at hx hy
    ext z
    simp only [uCell, mem_setOf_eq]
    refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j =>
      forall_congr' fun hij => ?_
    have h1 := congrFun hxy (i, j)
    simp only [sig, decide_eq_decide] at h1
    have hxn := hx.2 i j hij
    have hyn := hy.2 i j hij
    constructor <;> rintro ⟨hp, hm⟩ <;> constructor
    · intro h; exact hp (h1.mpr h)
    · intro h; exact hm (by rcases lt_or_gt_of_ne hxn with h' | h'; exact h'; exfalso; linarith [h1.mp h'])
    · intro h; exact hp (h1.mp h)
    · intro h; exact hm (by rcases lt_or_gt_of_ne hyn with h' | h'; exact h'; exfalso; linarith [h1.mpr h'])
  let S : Set (Fin n × Fin n → Bool) := sig '' uCut n
  have hSfin : S.Finite := Set.toFinite S
  have hsub : uNonCentreCellAreas n ⊆
      (fun s : Fin n × Fin n → Bool =>
        if h : ∃ x ∈ uCut n, sig x = s then
          (volume (uCell n h.choose)).toReal
        else 0) '' S := by
    rintro A ⟨x, hx, _, rfl⟩
    refine ⟨sig x, mem_image_of_mem sig hx, ?_⟩
    have hex : ∃ y ∈ uCut n, sig y = sig x := ⟨x, hx, rfl⟩
    dsimp only
    rw [dif_pos hex, connectedComponentIn_uCut_eq_uCell hn hx]
    congr 2
    exact hsig_eq hex.choose hex.choose_spec.1 x hx hex.choose_spec.2
  exact (hSfin.image _).subset hsub

/-! ### Lower Bound: Explicit Boundary Triangle `T₀` -/

/-- Exact value of `cross (uVert n j - uVert n i) (uVert n k - uVert n i)` via sine product. -/
lemma cross_uVert_sub (n i j k : ℕ) :
    cross (uVert n j - uVert n i) (uVert n k - uVert n i) =
      Real.sin (2 * Real.pi * ((j : ℝ) - i) / n) +
      Real.sin (2 * Real.pi * ((k : ℝ) - j) / n) +
      Real.sin (2 * Real.pi * ((i : ℝ) - k) / n) := by
  have he : ∀ m : ℕ, (uVert n m).re = Real.cos (2 * Real.pi * (m : ℝ) / n) ∧
      (uVert n m).im = Real.sin (2 * Real.pi * (m : ℝ) / n) := fun m => by
    rw [uVert_eq_exp_I]; exact ⟨exp_I_re _, exp_I_im _⟩
  unfold cross
  simp only [Complex.sub_re, Complex.sub_im, (he i).1, (he i).2, (he j).1, (he j).2,
    (he k).1, (he k).2]
  have h1 : 2 * Real.pi * ((j : ℝ) - i) / n = 2 * Real.pi * j / n - 2 * Real.pi * i / n := by ring
  have h2 : 2 * Real.pi * ((k : ℝ) - j) / n = 2 * Real.pi * k / n - 2 * Real.pi * j / n := by ring
  have h3 : 2 * Real.pi * ((i : ℝ) - k) / n = 2 * Real.pi * i / n - 2 * Real.pi * k / n := by ring
  rw [h1, h2, h3, Real.sin_sub, Real.sin_sub, Real.sin_sub]
  ring

lemma cross_uVert_pos {n : ℕ} {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    0 < cross (uVert n j - uVert n i) (uVert n k - uVert n i) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by have := k.isLt; omega : 0 < n)
  let a : ℝ := Real.pi * ((j.val : ℝ) - i.val) / n
  let b : ℝ := Real.pi * ((k.val : ℝ) - j.val) / n
  have ha0 : 0 < a := by
    have : (i.val : ℝ) < j.val := by exact_mod_cast hij
    exact div_pos (mul_pos Real.pi_pos (by linarith)) hn
  have hb0 : 0 < b := by
    have : (j.val : ℝ) < k.val := by exact_mod_cast hjk
    exact div_pos (mul_pos Real.pi_pos (by linarith)) hn
  have hab : a + b < Real.pi := by
    have hki : (k.val : ℝ) - i.val < n := by
      have hk : (k.val : ℝ) < n := by exact_mod_cast k.isLt
      have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      linarith
    have : a + b = Real.pi * ((k.val : ℝ) - i.val) / n := by simp only [a, b]; ring
    rw [this, div_lt_iff₀ hn]; nlinarith [Real.pi_pos]
  have htrig : cross (uVert n j - uVert n i) (uVert n k - uVert n i) =
      4 * Real.sin a * Real.sin b * Real.sin (a + b) := by
    rw [cross_uVert_sub]
    have h1 : 2 * Real.pi * ((j.val : ℝ) - i.val) / n = 2 * a := by simp only [a]; ring
    have h2 : 2 * Real.pi * ((k.val : ℝ) - j.val) / n = 2 * b := by simp only [b]; ring
    have h3 : 2 * Real.pi * ((i.val : ℝ) - k.val) / n = -(2 * (a + b)) := by simp only [a, b]; ring
    rw [h1, h2, h3, Real.sin_neg, Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul,
      Real.sin_add, Real.cos_add]
    linear_combination -2 * Real.sin a * Real.cos a * Real.sin_sq_add_cos_sq b -
      2 * Real.sin b * Real.cos b * Real.sin_sq_add_cos_sq a
  rw [htrig]
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)
  have hsab : 0 < Real.sin (a + b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hab
  positivity

/-- The inner apex `p₀ = (cos(2π/n) / cos(π/n)) * exp(I * π / n)` of the boundary triangle `T₀`. -/
noncomputable def apex0 (n : ℕ) : ℂ :=
  ((Real.cos (2 * Real.pi / n) / Real.cos (Real.pi / n) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((Real.pi / n : ℝ) : ℂ))

lemma apex0_mem_segment_02 {n : ℕ} (hn : 4 ≤ n) :
    apex0 n ∈ segment ℝ (uVert n 0) (uVert n 2) := by
  let θ : ℝ := Real.pi / n
  have hθ0 : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ4 : θ ≤ Real.pi / 4 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn)
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  -- Check: apex0 n = t • uVert n 2 + (1 - t) • uVert n 0 with t = 1 / (2 * cos θ)^2 ... wait:
  -- uVert n 0 = 1, uVert n 2 = exp(4 i θ).
  -- Point on segment: (1 - t) * 1 + t * exp(4 i θ).
  -- Multiply by exp(-i θ): (1 - t) exp(-i θ) + t exp(3 i θ).
  -- Imaginary part = -(1 - t) sin θ + t sin(3 θ) = 0 <=> t (sin(3θ) + sin θ) = sin θ
  -- <=> t (2 sin(2θ) cos θ) = sin θ <=> t (4 sin θ cos² θ) = sin θ <=> t = 1 / (4 cos² θ)!
  -- Real part = (1 - t) cos θ + t cos(3θ) = cos θ + t (cos(3θ) - cos θ) = cos θ - 2 t sin(2θ) sin θ
  --   = cos θ - (4 sin² θ cos θ) / (4 cos² θ) = (cos² θ - sin² θ) / cos θ = cos(2θ) / cos θ!!
  let t : ℝ := 1 / (4 * Real.cos θ ^ 2)
  have hcos2 : (1 : ℝ) / 2 ≤ Real.cos θ ^ 2 := by
    have hc : Real.cos (Real.pi / 4) ≤ Real.cos θ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hθ0.le (by linarith) hθ4
    rw [Real.cos_pi_div_four] at hc
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    unfold t; rw [div_le_one (by positivity)]; linarith
  refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
  -- Verify (1 - t) • uVert n 0 + t • uVert n 2 = apex0 n
  have h0 : uVert n 0 = 1 := by simp [uVert]
  have h2 : uVert n 2 = Complex.exp (Complex.I * ((4 * θ : ℝ) : ℂ)) := by
    rw [uVert_eq_exp_I]; congr 1; simp only [θ]; push_cast; ring
  rw [h0, h2]
  unfold apex0
  have h2θ : 2 * Real.pi / (n : ℝ) = 2 * θ := by simp only [θ]; ring
  rw [h2θ]
  change (1 - t) • (1 : ℂ) + t • Complex.exp (Complex.I * ((4 * θ : ℝ) : ℂ)) =
    ((Real.cos (2 * θ) / Real.cos θ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have h4 : (4 * θ : ℝ) = 2 * (2 * θ) := by ring
  have h3 : Real.sin (4 * θ) = 4 * Real.sin θ * Real.cos θ * Real.cos (2 * θ) := by
    rw [h4, Real.sin_two_mul, Real.sin_two_mul]; ring
  have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
    rw [h4, Real.cos_two_mul]
  have hc2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  apply Complex.ext
  · rw [Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.mul_re, Complex.mul_re,
      Complex.mul_re]
    simp only [Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, mul_one, exp_I_re, exp_I_im]
    rw [hc4, hc2]
    unfold t
    field_simp [hcos_pos.ne']
    ring
  · rw [Complex.add_im, Complex.real_smul, Complex.real_smul, Complex.mul_im, Complex.mul_im,
      Complex.mul_im]
    simp only [Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero, mul_one, exp_I_re, exp_I_im]
    rw [h3]
    unfold t
    field_simp [hcos_pos.ne']
    ring

lemma apex0_mem_segment_1nm1 {n : ℕ} (hn : 4 ≤ n) :
    apex0 n ∈ segment ℝ (uVert n 1) (uVert n (n - 1)) := by
  let θ : ℝ := Real.pi / n
  have hθ0 : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ4 : θ ≤ Real.pi / 4 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn)
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  -- By reflection across e^{i θ}: z ↦ exp(2 i θ) * star z fixes apex0 n and swaps uVert 0 ↔ uVert 1, uVert 2 ↔ uVert (n-1)!
  let rot : ℂ → ℂ := fun z => Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) * star z
  have hrot_u0 : rot (uVert n 0) = uVert n 1 := by
    simp only [rot, uVert_eq_exp_I, Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero,
      Complex.exp_zero, star_one, mul_one, Nat.cast_one, θ]
    congr 1; push_cast; ring
  have hrot_u2 : rot (uVert n 2) = uVert n (n - 1) := by
    simp only [rot, uVert_eq_exp_I, θ]
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-1, ?_⟩
    have hnR : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hsub : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    push_cast; rw [hsub]; field_simp [hnR]; ring
  have hrot_apex : rot (apex0 n) = apex0 n := by
    simp only [rot, apex0, θ]
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  rcases apex0_mem_segment_02 hn with ⟨a, b, ha, hb, hab, heq⟩
  refine ⟨a, b, ha, hb, hab, ?_⟩
  rw [← hrot_u0, ← hrot_u2, ← hrot_apex, ← heq]
  simp only [rot, Complex.real_smul, map_add, map_mul, Complex.star_def, Complex.conj_ofReal]
  ring

lemma cross_u0_u1_apex0 {n : ℕ} (hn : 4 ≤ n) :
    cross (uVert n 1 - uVert n 0) (apex0 n - uVert n 0) =
      2 * Real.sin (Real.pi / n) ^ 3 / Real.cos (Real.pi / n) := by
  let θ : ℝ := Real.pi / n
  have hθ0 : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ4 : θ ≤ Real.pi / 4 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn)
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2θ : 2 * Real.pi / (n : ℝ) = 2 * θ := by simp only [θ]; ring
  have h0 : uVert n 0 = 1 := by simp [uVert]
  have h1 : uVert n 1 = Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) := by
    rw [uVert_eq_exp_I]; congr 1; simp only [θ]; push_cast; ring
  have h1re : (uVert n 1).re = Real.cos (2 * θ) := by rw [h1, exp_I_re]
  have h1im : (uVert n 1).im = Real.sin (2 * θ) := by rw [h1, exp_I_im]
  have hapre : (apex0 n).re = Real.cos (2 * θ) / Real.cos θ * Real.cos θ := by
    unfold apex0; rw [h2θ, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, exp_I_re, exp_I_im, zero_mul, sub_zero, θ]
  have hapim : (apex0 n).im = Real.cos (2 * θ) / Real.cos θ * Real.sin θ := by
    unfold apex0; rw [h2θ, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, exp_I_re, exp_I_im, zero_mul, add_zero, θ]
  change cross (uVert n 1 - uVert n 0) (apex0 n - uVert n 0) = 2 * Real.sin θ ^ 3 / Real.cos θ
  unfold cross
  simp only [Complex.sub_re, Complex.sub_im, h0, Complex.one_re, Complex.one_im, h1re, h1im,
    hapre, hapim]
  rw [Real.sin_two_mul, Real.cos_two_mul]
  field_simp [hcos_pos.ne']
  linear_combination -2 * Real.sin θ * Real.sin_sq_add_cos_sq θ

/-- Open boundary triangle `T₀` inside `uCut n` that never contains `0`. -/
def tri0 (n : ℕ) : Set ℂ :=
  (fun p : ℝ × ℝ => uVert n 0 + p.1 • (uVert n 1 - uVert n 0) + p.2 • (apex0 n - uVert n 0)) ''
    {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

lemma tri0_subset_uPoly {n : ℕ} (hn : 4 ≤ n) : tri0 n ⊆ uPoly n := by
  have h0 : uVert n 0 ∈ uPoly n := subset_convexHull ℝ _ ⟨⟨0, by omega⟩, rfl⟩
  have h1 : uVert n 1 ∈ uPoly n := subset_convexHull ℝ _ ⟨⟨1, by omega⟩, rfl⟩
  have h2 : uVert n 2 ∈ uPoly n := subset_convexHull ℝ _ ⟨⟨2, by omega⟩, rfl⟩
  have hap : apex0 n ∈ uPoly n :=
    (convex_convexHull ℝ _).segment_subset h0 h2 (apex0_mem_segment_02 hn)
  rintro _ ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
  dsimp only
  have heq : uVert n 0 + s • (uVert n 1 - uVert n 0) + t • (apex0 n - uVert n 0) =
      (1 - s - t) • uVert n 0 + (s + t) • ((s / (s + t)) • uVert n 1 + (t / (s + t)) • apex0 n) := by
    have hst_pos : s + t ≠ 0 := by linarith
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hst_pos, mul_div_cancel₀ _ hst_pos]
    rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul]; abel
  rw [heq]
  have hmid : (s / (s + t)) • uVert n 1 + (t / (s + t)) • apex0 n ∈ uPoly n := by
    apply (convex_convexHull ℝ _) h1 hap (by positivity) (by positivity)
    field_simp [show s + t ≠ 0 by linarith]
  exact (convex_convexHull ℝ _) h0 hmid (by linarith) (by linarith) (by ring)

lemma tri0_isOpen {n : ℕ} (hn : 4 ≤ n) : IsOpen (tri0 n) := by
  have hdet : cross (uVert n 1 - uVert n 0) (apex0 n - uVert n 0) ≠ 0 := by
    rw [cross_u0_u1_apex0 hn]
    have hθ0 : 0 < Real.pi / n := div_pos Real.pi_pos (by positivity)
    have hθ4 : Real.pi / n ≤ Real.pi / 4 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn)
    have hs : 0 < Real.sin (Real.pi / n) := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
    have hc : 0 < Real.cos (Real.pi / n) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    positivity
  let v₁ := uVert n 1 - uVert n 0
  let v₂ := apex0 n - uVert n 0
  let L : (ℝ × ℝ) ≃ₗ[ℝ] ℂ :=
    LinearEquiv.ofBijective
      { toFun := fun p => p.1 • v₁ + p.2 • v₂
        map_add' := fun x y => by simp [add_smul]; abel
        map_smul' := fun r x => by simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul, smul_eq_mul] }
      ⟨fun x y hxy => by
        change x.1 • v₁ + x.2 • v₂ = y.1 • v₁ + y.2 • v₂ at hxy
        have hsub : (x.1 - y.1) • v₁ + (x.2 - y.2) • v₂ = 0 := by
          simp only [sub_smul]; linear_combination hxy
        have h1 : cross ((x.1 - y.1) • v₁ + (x.2 - y.2) • v₂) v₂ = 0 := by rw [hsub]; simp [cross]
        rw [cross_add_left, cross_smul_left, cross_smul_left, cross_self, mul_zero, add_zero] at h1
        have hx1 : x.1 = y.1 := by
          rcases mul_eq_zero.mp h1 with h | h; linarith; exact absurd h hdet
        have h2 : cross v₁ ((x.1 - y.1) • v₁ + (x.2 - y.2) • v₂) = 0 := by rw [hsub]; simp [cross]
        rw [cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, zero_add] at h2
        have hx2 : x.2 = y.2 := by
          rcases mul_eq_zero.mp h2 with h | h; linarith; exact absurd h hdet
        exact Prod.ext hx1 hx2,
      fun z => by
        let d := cross v₁ v₂
        have hd : d ≠ 0 := hdet
        refine ⟨(cross z v₂ / d, cross v₁ z / d), ?_⟩
        change (cross z v₂ / d) • v₁ + (cross v₁ z / d) • v₂ = z
        apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          field_simp [hd]; simp only [d, cross]; ring
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          field_simp [hd]; simp only [d, cross]; ring⟩
  let e : (ℝ × ℝ) ≃ₜ ℂ := (L.toContinuousLinearEquiv.toHomeomorph).trans (Homeomorph.addLeft (uVert n 0))
  have he_apply : ∀ p : ℝ × ℝ, e p = uVert n 0 + p.1 • v₁ + p.2 • v₂ := fun p => by
    change uVert n 0 + (p.1 • v₁ + p.2 • v₂) = _
    rw [add_assoc]
  have htri : tri0 n = e '' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} := by
    ext z; simp only [tri0, mem_image, he_apply, v₁, v₂]
  rw [htri]
  refine e.isOpenMap _ ?_
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

lemma tri0_subset_uCut {n : ℕ} (hn : 4 ≤ n) : tri0 n ⊆ uCut n := by
  intro z hz
  rw [mem_uCut_iff (by omega)]
  refine ⟨interior_maximal (tri0_subset_uPoly hn) (tri0_isOpen hn) hz, fun i j hij => ?_⟩
  -- WLOG i < j by antisymmetry of cross
  suffices hlt : ∀ a b : Fin n, a < b → cross (uVert n b - uVert n a) (z - uVert n a) ≠ 0 by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · intro hc
      apply hlt j i h
      have : cross (uVert n i - uVert n j) (z - uVert n j) =
          -cross (uVert n j - uVert n i) (z - uVert n i) := by
        have h1 : uVert n i - uVert n j = -(uVert n j - uVert n i) := by ring
        have h2 : z - uVert n j = (z - uVert n i) - (uVert n j - uVert n i) := by ring
        rw [h1, h2, cross_sub_right]
        unfold cross; simp; ring
      linarith
  intro a b hab
  rcases hz with ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
  have hlin : cross (uVert n b - uVert n a)
        (uVert n 0 + s • (uVert n 1 - uVert n 0) + t • (apex0 n - uVert n 0) - uVert n a) =
      (1 - s - t) * cross (uVert n b - uVert n a) (uVert n 0 - uVert n a) +
      s * cross (uVert n b - uVert n a) (uVert n 1 - uVert n a) +
      t * cross (uVert n b - uVert n a) (apex0 n - uVert n a) := by
    have : uVert n 0 + s • (uVert n 1 - uVert n 0) + t • (apex0 n - uVert n 0) - uVert n a =
        (1 - s - t) • (uVert n 0 - uVert n a) + s • (uVert n 1 - uVert n a) +
        t • (apex0 n - uVert n a) := by
      simp only [smul_sub, sub_smul, one_smul]; abel
    rw [this, cross_add_right, cross_add_right, cross_smul_right, cross_smul_right, cross_smul_right]
  rw [hlin]
  -- Helper: cross (u_b - u_a) (u_c - u_a) has known sign by cyclic order
  have hc_pos : ∀ c : Fin n, a < b → b < c → 0 < cross (uVert n b - uVert n a) (uVert n c - uVert n a) :=
    fun c h1 h2 => cross_uVert_pos h1 h2
  have hc_neg : ∀ c : Fin n, a < c → c < b → cross (uVert n b - uVert n a) (uVert n c - uVert n a) < 0 := by
    intro c h1 h2
    have hp := cross_uVert_pos h1 h2
    have : cross (uVert n b - uVert n a) (uVert n c - uVert n a) =
        -cross (uVert n c - uVert n a) (uVert n b - uVert n a) := cross_comm _ _
    linarith
  have hc_pos_lt : ∀ c : Fin n, c < a → a < b → 0 < cross (uVert n b - uVert n a) (uVert n c - uVert n a) := by
    intro c h1 h2
    have hp := cross_uVert_pos h1 h2
    have : cross (uVert n b - uVert n a) (uVert n c - uVert n a) =
        cross (uVert n a - uVert n c) (uVert n b - uVert n c) := by
      unfold cross; simp; ring
    linarith
  have hc_seg : ∀ u v : ℂ, apex0 n ∈ segment ℝ u v →
      (0 ≤ cross (uVert n b - uVert n a) (u - uVert n a) ∧
       0 ≤ cross (uVert n b - uVert n a) (v - uVert n a) →
       0 ≤ cross (uVert n b - uVert n a) (apex0 n - uVert n a)) ∧
      (cross (uVert n b - uVert n a) (u - uVert n a) ≤ 0 ∧
       cross (uVert n b - uVert n a) (v - uVert n a) ≤ 0 →
       cross (uVert n b - uVert n a) (apex0 n - uVert n a) ≤ 0) := by
    rintro u v ⟨p, q, hp, hq, hpq, heq⟩
    have hsplit : cross (uVert n b - uVert n a) (apex0 n - uVert n a) =
        p * cross (uVert n b - uVert n a) (u - uVert n a) +
        q * cross (uVert n b - uVert n a) (v - uVert n a) := by
      have : apex0 n - uVert n a = p • (u - uVert n a) + q • (v - uVert n a) := by
        rw [← heq, smul_sub, smul_sub]
        calc p • u + q • v - uVert n a = p • u + q • v - (p + q) • uVert n a := by rw [hpq, one_smul]
          _ = p • u - p • uVert n a + (q • v - q • uVert n a) := by rw [add_smul]; abel
      rw [this, cross_add_right, cross_smul_right, cross_smul_right]
    rw [hsplit]
    exact ⟨fun ⟨h1, h2⟩ => by nlinarith, fun ⟨h1, h2⟩ => by nlinarith⟩
  -- Case split on a.val: 0, 1, or ≥ 2
  by_cases ha0 : a.val = 0
  · by_cases hb1 : b.val = 1
    · have h0 : cross (uVert n b - uVert n a) (uVert n 0 - uVert n a) = 0 := by rw [ha0]; simp [cross]
      have h1 : cross (uVert n b - uVert n a) (uVert n 1 - uVert n a) = 0 := by rw [hb1]; exact cross_self _
      have hap : 0 < cross (uVert n b - uVert n a) (apex0 n - uVert n a) := by
        rw [ha0, hb1, cross_u0_u1_apex0 hn]
        have hθ0 : 0 < Real.pi / n := div_pos Real.pi_pos (by positivity)
        have hθ4 : Real.pi / n ≤ Real.pi / 4 :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn)
        have := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
        have := Real.cos_pos_of_mem_Ioo (x := Real.pi / n) ⟨by linarith, by linarith⟩
        positivity
      nlinarith
    · -- a = 0, b ≥ 2: u_0 on line, u_1 strictly negative, u_2 ≤ 0 => apex0 ≤ 0
      have hb2 : 2 ≤ b.val := by
        have : a.val < b.val := hab; omega
      have h0 : cross (uVert n b - uVert n a) (uVert n 0 - uVert n a) = 0 := by rw [ha0]; simp [cross]
      have h1 : cross (uVert n b - uVert n a) (uVert n 1 - uVert n a) < 0 :=
        hc_neg ⟨1, by omega⟩ (show a < ⟨1, by omega⟩ by change a.val < 1; omega)
          (show ⟨1, by omega⟩ < b by change 1 < b.val; omega)
      have h2 : cross (uVert n b - uVert n a) (uVert n 2 - uVert n a) ≤ 0 := by
        by_cases hb2eq : b.val = 2
        · rw [hb2eq, cross_self]
        · exact (hc_neg ⟨2, by omega⟩ (show a < ⟨2, by omega⟩ by change a.val < 2; omega)
            (show ⟨2, by omega⟩ < b by change 2 < b.val; omega)).le
      have hap := (hc_seg (uVert n 0) (uVert n 2) (apex0_mem_segment_02 hn)).2 ⟨h0.le, h2⟩
      nlinarith
  · by_cases ha1 : a.val = 1
    · -- a = 1 < b ≤ n-1: u_1 on line, u_0 > 0, u_{n-1} ≥ 0 => apex0 ≥ 0
      have h0 : 0 < cross (uVert n b - uVert n a) (uVert n 0 - uVert n a) :=
        hc_pos_lt ⟨0, by omega⟩ (show ⟨0, by omega⟩ < a by change 0 < a.val; omega) hab
      have h1 : cross (uVert n b - uVert n a) (uVert n 1 - uVert n a) = 0 := by rw [ha1]; simp [cross]
      have hnm1 : 0 ≤ cross (uVert n b - uVert n a) (uVert n (n - 1) - uVert n a) := by
        by_cases hbeq : b.val = n - 1
        · rw [hbeq, cross_self]
        · exact (hc_pos ⟨n - 1, by omega⟩ hab (show b < ⟨n - 1, by omega⟩ by change b.val < n - 1; omega)).le
      have hap := (hc_seg (uVert n 1) (uVert n (n - 1)) (apex0_mem_segment_1nm1 hn)).1 ⟨h1.ge, hnm1⟩
      nlinarith
    · -- 2 ≤ a < b ≤ n-1: u_0 > 0, u_1 > 0, u_2 ≥ 0 => apex0 ≥ 0
      have ha2 : 2 ≤ a.val := by omega
      have h0 : 0 < cross (uVert n b - uVert n a) (uVert n 0 - uVert n a) :=
        hc_pos_lt ⟨0, by omega⟩ (show ⟨0, by omega⟩ < a by change 0 < a.val; omega) hab
      have h1 : 0 < cross (uVert n b - uVert n a) (uVert n 1 - uVert n a) :=
        hc_pos_lt ⟨1, by omega⟩ (show ⟨1, by omega⟩ < a by change 1 < a.val; omega) hab
      have h2 : 0 ≤ cross (uVert n b - uVert n a) (uVert n 2 - uVert n a) := by
        by_cases ha2eq : a.val = 2
        · rw [ha2eq]; simp [cross]
        · exact (hc_pos_lt ⟨2, by omega⟩ (show ⟨2, by omega⟩ < a by change 2 < a.val; omega) hab).le
      have hap := (hc_seg (uVert n 0) (uVert n 2) (apex0_mem_segment_02 hn)).1 ⟨h0.le, h2⟩
      nlinarith

lemma lower_bound_uCut {n : ℕ} (hn : 4 ≤ n) :
    ∃ A ∈ uNonCentreCellAreas n, (1 / 8 : ℝ) ≤ (n : ℝ) * ((R n) ^ 2 * A) := by
  let x₀ : ℂ := uVert n 0 + (1 / 3 : ℝ) • (uVert n 1 - uVert n 0) + (1 / 3 : ℝ) • (apex0 n - uVert n 0)
  have hx₀_tri : x₀ ∈ tri0 n := ⟨(1/3, 1/3), ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩
  have hx₀_cut : x₀ ∈ uCut n := tri0_subset_uCut hn hx₀_tri
  have htri_conn : IsPreconnected (tri0 n) := by
    have hcvx : Convex ℝ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} := by
      intro x hx y hy a b ha hb hab
      change 0 < (a • x + b • y).1 ∧ 0 < (a • x + b • y).2 ∧ (a • x + b • y).1 + (a • x + b • y).2 < 1
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      refine ⟨?_, ?_, ?_⟩ <;> by_cases ha0 : a = 0
      · rw [ha0] at hab; simp [ha0]; nlinarith [hy.1]
      · nlinarith [hx.1, hy.1, lt_of_le_of_ne ha (Ne.symm ha0)]
      · rw [ha0] at hab; simp [ha0]; nlinarith [hy.2.1]
      · nlinarith [hx.2.1, hy.2.1, lt_of_le_of_ne ha (Ne.symm ha0)]
      · rw [ha0] at hab; simp [ha0]; nlinarith [hy.2.2]
      · nlinarith [hx.2.2, hy.2.2, lt_of_le_of_ne ha (Ne.symm ha0)]
    exact hcvx.isPreconnected.image _ (by fun_prop)
  have htri_sub : tri0 n ⊆ connectedComponentIn (uCut n) x₀ :=
    htri_conn.subset_connectedComponentIn hx₀_tri (tri0_subset_uCut hn)
  have h0_notin : (0 : ℂ) ∉ connectedComponentIn (uCut n) x₀ := by
    intro h0
    have h0_cut : (0 : ℂ) ∈ uCut n := connectedComponentIn_subset _ _ h0
    rw [connectedComponentIn_uCut_eq_uCell (by omega) hx₀_cut] at h0
    -- Use chord u_0 u_2!
    let i0 : Fin n := ⟨0, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    have hne : i0 ≠ i2 := by simp [i0, i2]
    have hx_neg : cross (uVert n i2 - uVert n i0) (x₀ - uVert n i0) < 0 := by
      have h00 : cross (uVert n 2 - uVert n 0) (uVert n 0 - uVert n 0) = 0 := by simp [cross]
      have hap : cross (uVert n 2 - uVert n 0) (apex0 n - uVert n 0) = 0 :=
        cross_eq_zero_of_mem_segment (apex0_mem_segment_02 hn)
      have h1 : cross (uVert n 2 - uVert n 0) (uVert n 1 - uVert n 0) < 0 := by
        have := cross_uVert_pos (n := n) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (k := ⟨2, by omega⟩)
          (by show 0 < 1; omega) (by show 1 < 2; omega)
        rw [cross_comm] at this; linarith
      have : x₀ - uVert n 0 = (1 / 3 : ℝ) • (uVert n 1 - uVert n 0) + (1 / 3 : ℝ) • (apex0 n - uVert n 0) := by
        simp only [x₀]; abel
      change cross (uVert n 2 - uVert n 0) (x₀ - uVert n 0) < 0
      rw [this, cross_add_right, cross_smul_right, cross_smul_right, hap, mul_zero, add_zero]
      linarith
    have h0_neg := (h0.2 i0 i2 hne).2 hx_neg
    -- Compute cross (u_2 - u_0) (0 - u_0) = sin(4π/n) ≥ 0!
    have h0_ge : 0 ≤ cross (uVert n i2 - uVert n i0) (0 - uVert n i0) := by
      have hu0 : uVert n i0 = 1 := by simp [i0, uVert]
      have hu2 : uVert n i2 = Complex.exp (Complex.I * ((4 * Real.pi / n : ℝ) : ℂ)) := by
        simp only [i2, uVert_eq_exp_I]; congr 1; push_cast; ring
      rw [hu0, hu2]
      have hcr_val : cross (Complex.exp (Complex.I * ((4 * Real.pi / n : ℝ) : ℂ)) - 1) (0 - 1) =
          Real.sin (4 * Real.pi / n) := by
        unfold cross
        simp only [Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im,
          Complex.one_re, Complex.one_im, exp_I_im]
        ring
      rw [hcr_val]
      have h1 : 0 ≤ 4 * Real.pi / n := by positivity
      have h2 : 4 * Real.pi / n ≤ Real.pi := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
        have : (4 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
    linarith
  refine ⟨(volume (connectedComponentIn (uCut n) x₀)).toReal, ⟨x₀, hx₀_cut, h0_notin, rfl⟩, ?_⟩
  -- Lower bound volume(tri0 n) via open box (0, 1/2) × (0, 1/2) ⊆ {0 < s, 0 < t, s + t < 1}
  have hbox_sub : (fun p : ℝ × ℝ => uVert n 0 + p.1 • (uVert n 1 - uVert n 0) +
      p.2 • (apex0 n - uVert n 0)) '' (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2)) ⊆ tri0 n := by
    apply image_mono
    rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩
    exact ⟨hs0, ht0, by linarith⟩
  have hvol_fin : volume (connectedComponentIn (uCut n) x₀) ≠ ⊤ := by
    have hsub : connectedComponentIn (uCut n) x₀ ⊆ Metric.ball 0 1 :=
      fun z hz => interior_uPoly_subset_ball n (connectedComponentIn_subset _ _ hz).1
    exact ne_top_of_le_ne_top (measure_ball_lt_top.ne) (measure_mono hsub)
  have hvol_ge : ENNReal.ofReal ((1 / 2 : ℝ) * (1 / 2) *
      |cross (uVert n 1 - uVert n 0) (apex0 n - uVert n 0)|) ≤
      volume (connectedComponentIn (uCut n) x₀) :=
    (volume_affine_open_box_ge (uVert n 0) (uVert n 1 - uVert n 0) (apex0 n - uVert n 0)
      (by norm_num) (by norm_num)).trans (measure_mono (hbox_sub.trans htri_sub))
  have htoReal : (1 / 2 : ℝ) * (1 / 2) * |cross (uVert n 1 - uVert n 0) (apex0 n - uVert n 0)| ≤
      (volume (connectedComponentIn (uCut n) x₀)).toReal := by
    have := ENNReal.toReal_mono hvol_fin hvol_ge
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hθ0 : 0 < Real.pi / n := div_pos Real.pi_pos (by positivity)
  have hθ4 : Real.pi / n ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn)
  have hs_pos : 0 < Real.sin (Real.pi / n) := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hc_pos : 0 < Real.cos (Real.pi / n) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc_le : Real.cos (Real.pi / n) ≤ 1 := Real.cos_le_one _
  have hcr : |cross (uVert n 1 - uVert n 0) (apex0 n - uVert n 0)| =
      2 * Real.sin (Real.pi / n) ^ 3 / Real.cos (Real.pi / n) := by
    rw [cross_u0_u1_apex0 hn, abs_of_pos (by positivity)]
  rw [hcr] at htoReal
  have hR2 : (R n) ^ 2 * ((1 / 2 : ℝ) * (1 / 2) * (2 * Real.sin (Real.pi / n) ^ 3 / Real.cos (Real.pi / n))) =
      Real.sin (Real.pi / n) / (8 * Real.cos (Real.pi / n)) := by
    unfold R; field_simp [hs_pos.ne', hc_pos.ne']; ring
  have h1 : (R n) ^ 2 * (volume (connectedComponentIn (uCut n) x₀)).toReal ≥
      Real.sin (Real.pi / n) / (8 * Real.cos (Real.pi / n)) := by
    rw [← hR2]; exact mul_le_mul_of_nonneg_left htoReal (by positivity)
  have hsin_ge : Real.pi / n / 2 ≤ Real.sin (Real.pi / n) :=
    sin_ge_half_mul hθ0.le (by linarith)
  have h2 : (Real.pi / n / 2) / 8 ≤ Real.sin (Real.pi / n) / (8 * Real.cos (Real.pi / n)) := by
    calc (Real.pi / n / 2) / 8
        ≤ Real.sin (Real.pi / n) / 8 := by linarith
      _ ≤ Real.sin (Real.pi / n) / (8 * Real.cos (Real.pi / n)) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h3 : (n : ℝ) * ((Real.pi / n / 2) / 8) = Real.pi / 16 := by field_simp [hn_pos.ne']; ring
  nlinarith

/-! ## Section 4: Parallel-Chord Width Bounds and Regimes 1, 5a, 5b -/

/-- For any `s : ℤ` and `a, b : ℕ` with `a + b = s (mod n)` (or `a + b = s`), the chord `u_a u_b`
has constant dot product `cos((b - a) * π / n)` with `exp(I * s * π / n)`. -/
lemma dotC_uVert_exp {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    dotC (uVert n a) (Complex.exp (Complex.I * ((((a + b : ℕ) : ℝ) * Real.pi / n : ℝ) : ℂ))) =
      Real.cos (((b : ℝ) - a) * Real.pi / n) ∧
    dotC (uVert n b) (Complex.exp (Complex.I * ((((a + b : ℕ) : ℝ) * Real.pi / n : ℝ) : ℂ))) =
      Real.cos (((b : ℝ) - a) * Real.pi / n) := by
  constructor <;> {
    unfold dotC
    rw [uVert_eq_exp_I, exp_I_re, exp_I_im, exp_I_re, exp_I_im, ← Real.cos_sub]
    push_cast
    have h1 : 2 * Real.pi * (a : ℝ) / n - ((a : ℝ) + b) * Real.pi / n =
        -(((b : ℝ) - a) * Real.pi / n) := by ring
    have h2 : 2 * Real.pi * (b : ℝ) / n - ((a : ℝ) + b) * Real.pi / n =
        ((b : ℝ) - a) * Real.pi / n := by ring
    first | (rw [h1, Real.cos_neg]) | (rw [h2])
  }

/-- Parallel chords perpendicular to `ν_s = exp(I * s * π / n)` forbid `dotC z ν_s = cos(t * π / n)`
for every `t` with `1 ≤ t ≤ n - 1` and `t ≡ s (mod 2)`. -/
lemma parallel_chord_avoid {n : ℕ} (hn : 4 ≤ n) {z : ℂ} (hz : z ∈ uCut n)
    (s t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ n - 1) (hpar : (s + t) % 2 = 0) :
    dotC z (Complex.exp (Complex.I * (((s : ℝ) * Real.pi / n : ℝ) : ℂ))) ≠
      Real.cos ((t : ℝ) * Real.pi / n) := by
  let m : ℕ := (s + 2 * n - t) / 2
  let a : ℕ := m % n
  let b : ℕ := (m + t) % n
  have h2m : 2 * m = s + 2 * n - t := by
    have : (s + 2 * n - t) % 2 = 0 := by omega
    omega
  have hab_ne : (⟨a, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ ⟨b, Nat.mod_lt _ (by omega)⟩ := by
    intro h
    have hval : a = b := congrArg Fin.val h
    have hmod_eq : (m + t) % n = m % n := hval.symm
    rw [Nat.add_mod] at hmod_eq
    have ht_mod : t % n = t := Nat.mod_eq_of_lt (by omega)
    rw [ht_mod] at hmod_eq
    have hlt2n : m % n + t < 2 * n := by have := Nat.mod_lt m (by omega : 0 < n); omega
    by_cases hlt : m % n + t < n
    · rw [Nat.mod_eq_of_lt hlt] at hmod_eq; omega
    · have hsub : (m % n + t) % n = m % n + t - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  let ν : ℂ := Complex.exp (Complex.I * (((s : ℝ) * Real.pi / n : ℝ) : ℂ))
  have hν_eq : Complex.exp (Complex.I * ((((m + (m + t) : ℕ) : ℝ) * Real.pi / n : ℝ) : ℂ)) = ν := by
    have hsum : m + (m + t) = s + 2 * n := by omega
    rw [hsum]
    simp only [ν]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    have hnR : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    push_cast; field_simp [hnR]
  have hda : dotC (uVert n a) ν = Real.cos ((t : ℝ) * Real.pi / n) := by
    rw [show uVert n a = uVert n m from uVert_mod (by omega) m, ← hν_eq]
    have h := (dotC_uVert_exp (by omega : 0 < n) m (m + t)).1
    convert h using 2; push_cast; ring
  have hdb : dotC (uVert n b) ν = Real.cos ((t : ℝ) * Real.pi / n) := by
    rw [show uVert n b = uVert n (m + t) from uVert_mod (by omega) (m + t), ← hν_eq]
    have h := (dotC_uVert_exp (by omega : 0 < n) m (m + t)).2
    convert h using 2; push_cast; ring
  intro hdz
  have h1 : dotC (uVert n b - uVert n a) ν = 0 := by
    unfold dotC at hda hdb ⊢; simp; linarith
  have h2 : dotC (z - uVert n a) ν = 0 := by
    unfold dotC at hda hdz ⊢; simp; linarith
  have hν1 : ‖ν‖ = 1 := exp_I_norm _
  have hν_ne : ν.re ^ 2 + ν.im ^ 2 = 1 := by
    have := Complex.sq_norm ν; rw [hν1, Complex.normSq_apply] at this; nlinarith
  have hcr0 : cross (uVert n b - uVert n a) (z - uVert n a) = 0 := by
    unfold dotC at h1 h2; unfold cross
    have hmul : (ν.re ^ 2 + ν.im ^ 2) * ((uVert n b - uVert n a).re * (z - uVert n a).im -
        (uVert n b - uVert n a).im * (z - uVert n a).re) = 0 := by
      linear_combination (ν.re * (z - uVert n a).im - ν.im * (z - uVert n a).re) * h1 -
        (ν.re * (uVert n b - uVert n a).im - ν.im * (uVert n b - uVert n a).re) * h2
    rw [hν_ne, one_mul] at hmul; exact hmul
  exact ((mem_uCut_iff (by omega)).mp hz).2 ⟨a, Nat.mod_lt _ (by omega)⟩
    ⟨b, Nat.mod_lt _ (by omega)⟩ hab_ne hcr0

/-- Width of any cell `K = uCell n x` in direction `ν_s = exp(I * s * π / n)` is at most `2π/n`. -/
lemma cell_width_dir_le {n : ℕ} (hn : 4 ≤ n) {x : ℂ} (hx : x ∈ uCut n) (s : ℕ) :
    ∃ t : ℕ, t + 2 ≤ n + 2 ∧ (s + t) % 2 = 0 ∧
      ∀ z ∈ uCell n x,
        Real.cos (((min (t + 2) n : ℕ) : ℝ) * Real.pi / n) ≤
          dotC z (Complex.exp (Complex.I * (((s : ℝ) * Real.pi / n : ℝ) : ℂ))) ∧
        dotC z (Complex.exp (Complex.I * (((s : ℝ) * Real.pi / n : ℝ) : ℂ))) ≤
          Real.cos ((t : ℝ) * Real.pi / n) := by
  let ν : ℂ := Complex.exp (Complex.I * (((s : ℝ) * Real.pi / n : ℝ) : ℂ))
  have hν1 : ‖ν‖ = 1 := exp_I_norm _
  let S : Finset ℕ := (Finset.range (n + 1)).filter (fun t => (s + t) % 2 = 0 ∧
    dotC x ν ≤ Real.cos ((t : ℝ) * Real.pi / n))
  have hS_ne : S.Nonempty := by
    by_cases hs : s % 2 = 0
    · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩⟩
      simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero]
      have h1 := (abs_le.mp (abs_dotC_le_mul_norm x ν)).2
      have h2 := uCut_norm_lt_one hx
      rw [hν1, mul_one] at h1; linarith
    · refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩⟩
      have hbd : ∀ w ∈ uPoly n, dotC w ν ≤ Real.cos (Real.pi / n) := by
        apply convexHull_min (t := {w : ℂ | dotC w ν ≤ Real.cos (Real.pi / n)})
        · rintro _ ⟨k, rfl⟩
          change dotC (uVert n k) ν ≤ Real.cos (Real.pi / n)
          unfold dotC
          simp only [ν, uVert_eq_exp_I, exp_I_re, exp_I_im]
          rw [← Real.cos_sub]
          have hsub : 2 * Real.pi * (k.val : ℝ) / n - (s : ℝ) * Real.pi / n =
              (((2 * (k.val : ℤ) - s : ℤ) : ℝ) * Real.pi / n) := by push_cast; ring
          rw [hsub]
          let m : ℤ := 2 * (k.val : ℤ) - s
          have hm_odd : m % 2 ≠ 0 := by omega
          let r : ℤ := (m + n) % (2 * n) - n
          have hr_cong : ∃ q : ℤ, m = r + q * (2 * n) := by
            refine ⟨(m + n) / (2 * n), ?_⟩
            have hdiv := Int.emod_add_mul_ediv (m + n) (2 * n)
            have hrdef : r = (m + n) % (2 * n) - n := rfl
            linarith
          rcases hr_cong with ⟨q, hq⟩
          have hr_lo : -(n : ℤ) ≤ r := by
            have := Int.emod_nonneg (m + n) (by omega : (2 * (n : ℤ)) ≠ 0); omega
          have hr_hi : r < n := by
            have := Int.emod_lt_of_pos (m + n) (by omega : (0 : ℤ) < 2 * n); omega
          have hr_odd : r % 2 ≠ 0 := by
            have hq2 : m = r + 2 * (q * n) := by linarith
            omega
          have hr_abs : 1 ≤ |r| := by
            have hr_ne : r ≠ 0 := by intro h0; rw [h0] at hr_odd; simp at hr_odd
            exact Int.one_le_abs hr_ne
          have hcos_eq : Real.cos ((m : ℝ) * Real.pi / n) = Real.cos ((|r| : ℝ) * Real.pi / n) := by
            have h1 : (m : ℝ) * Real.pi / n = (r : ℝ) * Real.pi / n + (q : ℝ) * (2 * Real.pi) := by
              rw [hq]; push_cast; field_simp [show (n : ℝ) ≠ 0 by positivity]
            rw [h1, Real.cos_add_int_mul_two_pi]
            rcases le_or_gt 0 r with hr0 | hr0
            · rw [abs_of_nonneg (show (0 : ℝ) ≤ r by exact_mod_cast hr0)]
            · rw [abs_of_neg (show (r : ℝ) < 0 by exact_mod_cast hr0),
                show -(r : ℝ) * Real.pi / n = -((r : ℝ) * Real.pi / n) by ring, Real.cos_neg]
          rw [hcos_eq]
          have hle1 : Real.pi / n ≤ (|r| : ℝ) * Real.pi / n := by
            have h1 : (1 : ℝ) ≤ (|r| : ℝ) := by exact_mod_cast hr_abs
            have : 0 < Real.pi / n := div_pos Real.pi_pos (by positivity)
            nlinarith [show (|r| : ℝ) * Real.pi / n = (|r| : ℝ) * (Real.pi / n) by ring]
          have hle2 : (|r| : ℝ) * Real.pi / n ≤ Real.pi := by
            have hr_le : |r| ≤ n := abs_le.mpr ⟨hr_lo, hr_hi.le⟩
            have h1 : (|r| : ℝ) ≤ n := by exact_mod_cast hr_le
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
            nlinarith [Real.pi_pos]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hle2 hle1
        · intro u hu v hv a b ha hb hab
          change dotC (a • u + b • v) ν ≤ Real.cos (Real.pi / n)
          have hlin : dotC (a • u + b • v) ν = a * dotC u ν + b * dotC v ν := by
            unfold dotC; simp; ring
          rw [hlin]
          calc a * dotC u ν + b * dotC v ν
              ≤ a * Real.cos (Real.pi / n) + b * Real.cos (Real.pi / n) :=
                add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
            _ = Real.cos (Real.pi / n) := by linear_combination Real.cos (Real.pi / n) * hab
      simpa using hbd x (interior_subset hx.1)
  let t : ℕ := S.max' hS_ne
  have ht_mem : t ∈ S := Finset.max'_mem S hS_ne
  have ht_le_n : t ≤ n := by have := (Finset.mem_filter.mp ht_mem).1; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
  have ht_par : (s + t) % 2 = 0 := (Finset.mem_filter.mp ht_mem).2.1
  have ht_le : dotC x ν ≤ Real.cos ((t : ℝ) * Real.pi / n) := (Finset.mem_filter.mp ht_mem).2.2
  have ht2_le : Real.cos (((min (t + 2) n : ℕ) : ℝ) * Real.pi / n) ≤ dotC x ν := by
    by_cases hlt : t + 2 ≤ n
    · rw [Nat.min_eq_left hlt]
      by_contra hgt; push_neg at hgt
      have hmem : t + 2 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, hgt.le⟩
      have := Finset.le_max' S (t + 2) hmem; omega
    · rw [Nat.min_eq_right (by omega : n ≤ t + 2)]
      have : (n : ℝ) * Real.pi / n = Real.pi := by field_simp [show (n : ℝ) ≠ 0 by positivity]
      rw [this, Real.cos_pi]
      have h1 := (abs_le.mp (abs_dotC_le_mul_norm x ν)).1
      have h2 := uCut_norm_lt_one hx
      rw [hν1, mul_one] at h1; linarith
  refine ⟨t, by omega, ht_par, fun z hz => ?_⟩
  have hcell_sub := uCell_subset_uCut (by omega) hx
  have hseg_in : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • x + u • z ∈ uCut n := by
    intro u hu
    exact hcell_sub (uCell_convex n x ⟨hx.1, fun _ _ _ => ⟨id, id⟩⟩ hz (by linarith [hu.2]) hu.1 (by ring))
  constructor
  · by_contra hbad; push_neg at hbad
    by_cases hlt : t + 2 ≤ n - 1
    · have hmin : min (t + 2) n = t + 2 := Nat.min_eq_left (by omega)
      rw [hmin] at hbad ht2_le
      let g : ℝ → ℝ := fun u => dotC ((1 - u) • x + u • z) ν
      have hcont : ContinuousOn g (Icc 0 1) := by unfold g dotC; fun_prop
      have hg0 : g 0 = dotC x ν := by simp [g]
      have hg1 : g 1 = dotC z ν := by simp [g]
      have hivt : Real.cos (((t + 2 : ℕ) : ℝ) * Real.pi / n) ∈ g '' Icc 0 1 :=
        intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont
          ⟨by rw [hg1]; exact hbad.le, by rw [hg0]; exact ht2_le⟩
      rcases hivt with ⟨u, hu, hgu⟩
      exact parallel_chord_avoid hn (hseg_in u hu) s (t + 2) (by omega) hlt (by omega) hgu
    · have hmin : min (t + 2) n = n := by omega
      rw [hmin] at hbad
      have : (n : ℝ) * Real.pi / n = Real.pi := by field_simp [show (n : ℝ) ≠ 0 by positivity]
      rw [this, Real.cos_pi] at hbad
      have h1 := (abs_le.mp (abs_dotC_le_mul_norm z ν)).1
      have h2 := uCut_norm_lt_one (hcell_sub hz)
      rw [hν1, mul_one] at h1; linarith
  · by_contra hbad; push_neg at hbad
    by_cases ht0 : 1 ≤ t ∧ t ≤ n - 1
    · let g : ℝ → ℝ := fun u => dotC ((1 - u) • x + u • z) ν
      have hcont : ContinuousOn g (Icc 0 1) := by unfold g dotC; fun_prop
      have hg0 : g 0 = dotC x ν := by simp [g]
      have hg1 : g 1 = dotC z ν := by simp [g]
      have hivt : Real.cos ((t : ℝ) * Real.pi / n) ∈ g '' Icc 0 1 :=
        intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont
          ⟨by rw [hg0]; exact ht_le, by rw [hg1]; exact hbad.le⟩
      rcases hivt with ⟨u, hu, hgu⟩
      exact parallel_chord_avoid hn (hseg_in u hu) s t ht0.1 ht0.2 ht_par hgu
    · by_cases hteq0 : t = 0
      · rw [hteq0] at hbad; simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero] at hbad
        have h1 := (abs_le.mp (abs_dotC_le_mul_norm z ν)).2
        have h2 := uCut_norm_lt_one (hcell_sub hz)
        rw [hν1, mul_one] at h1; linarith
      · have htn : t = n := by omega
        rw [htn] at ht_le
        have : (n : ℝ) * Real.pi / n = Real.pi := by field_simp [show (n : ℝ) ≠ 0 by positivity]
        rw [this, Real.cos_pi] at ht_le
        have h1 := (abs_le.mp (abs_dotC_le_mul_norm x ν)).1
        have h2 := uCut_norm_lt_one hx
        rw [hν1, mul_one] at h1; linarith

lemma cell_diam_le {n : ℕ} (hn : 10 ≤ n) {x : ℂ} (hx : x ∈ uCut n) :
    ∀ z w : ℂ, z ∈ uCell n x → w ∈ uCell n x → ‖z - w‖ ≤ 32 / (n : ℝ) := by
  rcases cell_width_dir_le (by omega) hx 0 with ⟨t0, ht0_le, _, h0⟩
  rcases cell_width_dir_le (by omega) hx (n / 2) with ⟨t1, ht1_le, _, h1⟩
  have hdiff : ∀ (t : ℕ), t ≤ n →
      Real.cos ((t : ℝ) * Real.pi / n) - Real.cos (((min (t + 2) n : ℕ) : ℝ) * Real.pi / n) ≤
        2 * Real.pi / n := by
    intro t htn
    have hlip := Real.abs_cos_sub_cos_le ((t : ℝ) * Real.pi / n) (((min (t + 2) n : ℕ) : ℝ) * Real.pi / n)
    have hge : (t : ℝ) ≤ ((min (t + 2) n : ℕ) : ℝ) := by exact_mod_cast (show t ≤ min (t + 2) n by omega)
    have hle : ((min (t + 2) n : ℕ) : ℝ) ≤ (t : ℝ) + 2 := by exact_mod_cast Nat.min_le_left (t + 2) n
    have hab : |(t : ℝ) * Real.pi / n - ((min (t + 2) n : ℕ) : ℝ) * Real.pi / n| ≤ 2 * Real.pi / n := by
      have hfac : ((min (t + 2) n : ℕ) : ℝ) * Real.pi / n - (t : ℝ) * Real.pi / n =
          (((min (t + 2) n : ℕ) : ℝ) - t) * Real.pi / n := by ring
      rw [abs_sub_comm, hfac, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
    exact (abs_le.mp (hlip.trans hab)).2
  intro z w hz hw
  have hre : |(z - w).re| ≤ 2 * Real.pi / n := by
    have hz0 := h0 z hz
    have hw0 := h0 w hw
    simp only [Nat.cast_zero, zero_mul, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      dotC, Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero] at hz0 hw0
    have hd := hdiff t0 (by omega)
    rw [abs_le]; simp only [Complex.sub_re]; constructor <;> linarith
  let α : ℝ := ((n / 2 : ℕ) : ℝ) * Real.pi / n
  let ν₁ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hν1_re : ν₁.re = Real.cos α := exp_I_re α
  have hν1_im : ν₁.im = Real.sin α := exp_I_im α
  have hα_lo : Real.pi / 2 - Real.pi / n ≤ α := by
    have hndiv : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
      have hnat : n ≤ 2 * (n / 2) + 1 := by omega
      have hreal : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    simp only [α]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < n)]
    have : (Real.pi / 2 - Real.pi / n) * n = Real.pi * ((n : ℝ) - 2) / 2 := by
      field_simp [show (n : ℝ) ≠ 0 by positivity]
    rw [this]; nlinarith [Real.pi_pos]
  have hα_hi : α ≤ Real.pi / 2 := by
    have hndiv : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : 2 * (n / 2) ≤ n := by omega
      exact_mod_cast this
    simp only [α]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
    nlinarith [Real.pi_pos]
  have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin α := by
    have h1 : Real.pi / 4 ≤ α := by
      have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
      have : Real.pi / n ≤ Real.pi / 4 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
      linarith
    have h2 : Real.sin (Real.pi / 4) ≤ Real.sin α :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hα_hi h1
    rw [Real.sin_pi_div_four] at h2
    have : (1 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    linarith
  have hcos_le : |Real.cos α| ≤ 1 := Real.abs_cos_le_one α
  have hdot1 : |dotC (z - w) ν₁| ≤ 2 * Real.pi / n := by
    have hz1 : Real.cos (((min (t1 + 2) n : ℕ) : ℝ) * Real.pi / n) ≤ dotC z ν₁ ∧
        dotC z ν₁ ≤ Real.cos ((t1 : ℝ) * Real.pi / n) := h1 z hz
    have hw1 : Real.cos (((min (t1 + 2) n : ℕ) : ℝ) * Real.pi / n) ≤ dotC w ν₁ ∧
        dotC w ν₁ ≤ Real.cos ((t1 : ℝ) * Real.pi / n) := h1 w hw
    have hd := hdiff t1 (by omega)
    have hsub : dotC (z - w) ν₁ = dotC z ν₁ - dotC w ν₁ := by unfold dotC; simp; ring
    rw [hsub, abs_le]; constructor <;> linarith
  have him : |(z - w).im| ≤ 8 * Real.pi / n := by
    have hdec : (z - w).im * Real.sin α = dotC (z - w) ν₁ - (z - w).re * Real.cos α := by
      unfold dotC; rw [hν1_re, hν1_im]; ring
    have h1' : |(z - w).im * Real.sin α| ≤ |dotC (z - w) ν₁| + |(z - w).re * Real.cos α| := by
      rw [hdec]; exact abs_sub _ _
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < Real.sin α)] at h1'
    have h2' : |(z - w).re| * |Real.cos α| ≤ 2 * Real.pi / n := by
      calc |(z - w).re| * |Real.cos α| ≤ (2 * Real.pi / n) * 1 :=
            mul_le_mul hre hcos_le (abs_nonneg _) (by positivity)
        _ = 2 * Real.pi / n := mul_one _
    have h3' : (1 / 2 : ℝ) * |(z - w).im| ≤ |(z - w).im| * Real.sin α := by
      nlinarith [abs_nonneg (z - w).im]
    have h4' : 8 * Real.pi / n = 4 * (2 * Real.pi / n) := by ring
    linarith
  have hnorm_le : ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := by
    have h1 : ‖z - w‖ ^ 2 ≤ (|(z - w).re| + |(z - w).im|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_abs (z - w).re, sq_abs (z - w).im, abs_nonneg (z - w).re, abs_nonneg (z - w).im]
    nlinarith [norm_nonneg (z - w), abs_nonneg (z - w).re, abs_nonneg (z - w).im]
  have hpi32 : 10 * Real.pi ≤ 32 := by linarith [Real.pi_lt_d2]
  have hn_pos : (0 : ℝ) < n := by positivity
  calc ‖z - w‖ ≤ 2 * Real.pi / n + 8 * Real.pi / n := by linarith
    _ = (10 * Real.pi) / n := by ring
    _ ≤ 32 / n := div_le_div_of_nonneg_right hpi32 hn_pos.le

private lemma mod_add_sub_mod {n k j : ℕ} (hn : 0 < n) (hj : j < n) :
    (k + (j + n - k % n) % n) % n = j := by
  have hk : k % n < n := Nat.mod_lt k hn
  have h1 : (k + (j + n - k % n) % n) % n = (k % n + (j + n - k % n)) % n := by
    rw [Nat.add_mod, Nat.mod_mod]; conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
  have hsum : k % n + (j + n - k % n) = j + n := by omega
  rw [h1, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Rotation by `uVert n k` preserves `uCut n`, `0`, `uCell n`, and Lebesgue measure. -/
lemma mul_uVert_uCut {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (fun z : ℂ => uVert n k * z) '' uCut n = uCut n := by
  have hu_mul : ∀ j : ℕ, uVert n k * uVert n j = uVert n ((k + j) % n) := fun j => by
    rw [uVert_mod hn, uVert_eq_exp_I, uVert_eq_exp_I, uVert_eq_exp_I, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hu_ne : uVert n k ≠ 0 := by intro h; have := uVert_norm n k; rw [h, norm_zero] at this; norm_num at this
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (uVert n k) hu_ne
  have hrange : (fun z => uVert n k * z) '' (Set.range fun j : Fin n => uVert n j) =
      Set.range fun j : Fin n => uVert n j := by
    ext z; simp only [mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨⟨(k + j.val) % n, Nat.mod_lt _ hn⟩, (hu_mul j.val).symm⟩
    · rintro ⟨j, rfl⟩
      let j' : ℕ := (j.val + n - k % n) % n
      refine ⟨uVert n j', ⟨⟨j', Nat.mod_lt _ hn⟩, rfl⟩, ?_⟩
      rw [hu_mul, mod_add_sub_mod hn j.isLt]
  have hpoly : e '' uPoly n = uPoly n := by
    change (LinearMap.mulLeft ℝ (uVert n k)) '' convexHull ℝ _ = _
    rw [LinearMap.image_convexHull]
    exact congrArg (convexHull ℝ) hrange
  have hint : e '' interior (uPoly n) = interior (uPoly n) := by
    rw [e.image_interior, hpoly]
  have hseg : e '' (⋃ i : Fin n, ⋃ j : Fin n, segment ℝ (uVert n i) (uVert n j)) =
      ⋃ i : Fin n, ⋃ j : Fin n, segment ℝ (uVert n i) (uVert n j) := by
    ext z; simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨w, ⟨i, j, hw⟩, rfl⟩
      refine ⟨⟨(k + i.val) % n, Nat.mod_lt _ hn⟩, ⟨(k + j.val) % n, Nat.mod_lt _ hn⟩, ?_⟩
      rw [← hu_mul, ← hu_mul]
      rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨a, b, ha, hb, hab, ?_⟩
      change (a • (uVert n k * uVert n i.val) + b • (uVert n k * uVert n j.val)) =
        uVert n k * (a • uVert n i.val + b • uVert n j.val)
      simp only [Complex.real_smul]; ring
    · rintro ⟨i, j, hz⟩
      let i' : ℕ := (i.val + n - k % n) % n
      let j' : ℕ := (j.val + n - k % n) % n
      have hi : uVert n k * uVert n i' = uVert n i.val := by
        rw [hu_mul, mod_add_sub_mod hn i.isLt]
      have hj : uVert n k * uVert n j' = uVert n j.val := by
        rw [hu_mul, mod_add_sub_mod hn j.isLt]
      refine ⟨(uVert n k)⁻¹ * z, ⟨⟨i', Nat.mod_lt _ hn⟩, ⟨j', Nat.mod_lt _ hn⟩, ?_⟩, ?_⟩
      · rcases hz with ⟨a, b, ha, hb, hab, heq⟩
        refine ⟨a, b, ha, hb, hab, ?_⟩
        rw [← heq, ← hi, ← hj]; simp only [Complex.real_smul]; field_simp [hu_ne]
      · change uVert n k * ((uVert n k)⁻¹ * z) = z
        rw [mul_inv_cancel_left₀ hu_ne]
  change e '' (interior (uPoly n) \ _) = _
  rw [image_sdiff e.injective, hint, hseg]; rfl

lemma volume_mul_unit (u : ℂ) (hu : ‖u‖ = 1) (S : Set ℂ) :
    volume ((fun z : ℂ => u * z) '' S) = volume S := by
  let L : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z => u * z
      invFun := fun z => star u * z
      map_add' := fun x y => mul_add u x y
      map_smul' := fun r x => by simp [Complex.real_smul]; ring
      left_inv := fun z => by
        dsimp only
        have h : star u * u = 1 := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.sq_norm, hu]; norm_num
        rw [← mul_assoc, h, one_mul]
      right_inv := fun z => by
        dsimp only
        have h : u * star u = 1 := by
          rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hu]; norm_num
        rw [← mul_assoc, h, one_mul]
      norm_map' := fun z => by change ‖u * z‖ = ‖z‖; rw [norm_mul, hu, one_mul] }
  have hmp : MeasurePreserving L volume volume := L.measurePreserving
  have h1 := hmp.measure_preimage_emb L.toHomeomorph.measurableEmbedding (s := L '' S)
  rw [Set.preimage_image_eq _ L.injective] at h1
  exact h1.symm

lemma rotate_uCell_eq {n : ℕ} (hn : 0 < n) (k : ℕ) {x : ℂ} (hx : x ∈ uCut n) :
    uVert n k * x ∈ uCut n ∧
    ((0 : ℂ) ∉ uCell n x → (0 : ℂ) ∉ uCell n (uVert n k * x)) ∧
    volume (uCell n (uVert n k * x)) = volume (uCell n x) ∧
    (fun z => uVert n k * z) '' uCell n x = uCell n (uVert n k * x) := by
  have hu_ne : uVert n k ≠ 0 := by intro h; have := uVert_norm n k; rw [h, norm_zero] at this; norm_num at this
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (uVert n k) hu_ne
  have heCut : e '' uCut n = uCut n := mul_uVert_uCut hn k
  have hkx : uVert n k * x ∈ uCut n := heCut ▸ mem_image_of_mem e hx
  have himg : (fun z => uVert n k * z) '' uCell n x = uCell n (uVert n k * x) := by
    rw [← connectedComponentIn_uCut_eq_uCell hn hx, ← connectedComponentIn_uCut_eq_uCell hn hkx]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 : IsConnected (e '' connectedComponentIn (uCut n) x) :=
        (isConnected_connectedComponentIn_iff.mpr hx).image e e.continuous.continuousOn
      have h2 : e '' connectedComponentIn (uCut n) x ⊆ uCut n :=
        (image_mono (connectedComponentIn_subset (uCut n) x)).trans (le_of_eq heCut)
      have h3 : e x ∈ e '' connectedComponentIn (uCut n) x :=
        mem_image_of_mem e (mem_connectedComponentIn hx)
      exact h1.isPreconnected.subset_connectedComponentIn h3 h2 (mem_image_of_mem e hz)
    · intro hy
      have hy_in : y ∈ e '' uCut n := heCut.symm ▸ connectedComponentIn_subset _ _ hy
      rcases hy_in with ⟨z, hz, rfl⟩
      refine ⟨z, ?_, rfl⟩
      have h1 : IsConnected (e.symm '' connectedComponentIn (uCut n) (e x)) :=
        (isConnected_connectedComponentIn_iff.mpr hkx).image e.symm e.symm.continuous.continuousOn
      have h2 : e.symm '' connectedComponentIn (uCut n) (e x) ⊆ uCut n := by
        rintro _ ⟨w, hw, rfl⟩
        have hw' : w ∈ e '' uCut n := heCut.symm ▸ connectedComponentIn_subset _ _ hw
        rcases hw' with ⟨u, hu, rfl⟩; simpa using hu
      have h3 : x ∈ e.symm '' connectedComponentIn (uCut n) (e x) :=
        ⟨e x, mem_connectedComponentIn hkx, by simp⟩
      exact h1.isPreconnected.subset_connectedComponentIn h3 h2 ⟨e z, hy, by simp⟩
  refine ⟨hkx, fun h0 h0' => h0 ?_, ?_, himg⟩
  · rw [← himg] at h0'
    rcases h0' with ⟨z, hz, hze⟩
    have hz0 : z = 0 := by
      rcases mul_eq_zero.mp hze with h | h
      · exact absurd h hu_ne
      · exact h
    exact hz0 ▸ hz
  · rw [← himg, volume_mul_unit (uVert n k) (uVert_norm n k)]

/-- For any `z ≠ 0`, we can rotate by `uVert n k` so that `uVert n k * z` has `|arg| ≤ π / n`,
i.e. `(w).re > 0` and `|w.im| ≤ w.re * tan(π/n)`, even simpler: `w = ‖z‖ * exp(I * θ)` with `|θ| ≤ π / n`. -/
lemma exists_rotate_small_angle {n : ℕ} (hn : 4 ≤ n) (z : ℂ) (hz : z ≠ 0) :
    ∃ (k : ℕ) (θ : ℝ), |θ| ≤ Real.pi / n ∧
      uVert n k * z = ((‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  let φ : ℝ := Complex.arg z
  let m : ℤ := round (-φ * (n : ℝ) / (2 * Real.pi))
  let k : ℕ := (m % (n : ℤ)).toNat
  let θ : ℝ := φ + 2 * Real.pi * (m : ℝ) / n
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hθ_abs : |θ| ≤ Real.pi / n := by
    have hround : |-φ * (n : ℝ) / (2 * Real.pi) - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have heq : θ = -((-φ * (n : ℝ) / (2 * Real.pi) - (m : ℝ)) * (2 * Real.pi / n)) := by
      simp only [θ]; field_simp [h2pi_pos.ne', hn_pos.ne']; ring
    rw [heq, abs_neg, abs_mul, abs_of_pos (div_pos h2pi_pos hn_pos)]
    have hmul : (1 / 2 : ℝ) * (2 * Real.pi / n) = Real.pi / n := by ring
    have hpos : 0 < 2 * Real.pi / n := div_pos h2pi_pos hn_pos
    nlinarith
  refine ⟨k, θ, hθ_abs, ?_⟩
  have hpolar : z = ((‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [mul_comm (φ : ℂ) Complex.I] at this; exact this.symm
  have huk : uVert n k = Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / n : ℝ) : ℂ)) :=
    uVert_emod (by omega) m
  calc uVert n k * z
      = Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / n : ℝ) : ℂ)) *
          (((‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by rw [huk, ← hpolar]
    _ = ((‖z‖ : ℝ) : ℂ) * (Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / n : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (φ : ℂ))) := by ring
    _ = ((‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 2; simp only [θ]; push_cast; ring

/-- Tight x-width bound near `Re(z) ≈ 1`: if `1 - x.re ≤ δ'` (with `0 ≤ δ'`), then
`∀ z w ∈ uCell n x, |(z - w).re| ≤ (2π / n) * (3 * √δ' + 2π / n)`. -/
lemma cell_xwidth_le {n : ℕ} (hn : 10 ≤ n) {x : ℂ} (hx : x ∈ uCut n) {δ' : ℝ}
    (hδ'0 : 0 ≤ δ') (hδ' : 1 - x.re ≤ δ') :
    ∃ a b : ℝ, a ≤ b ∧ b - a ≤ (2 * Real.pi / n) * (3 * Real.sqrt δ' + 2 * Real.pi / n) ∧
      ∀ z ∈ uCell n x, z.re ∈ Icc a b := by
  rcases cell_width_dir_le (by omega) hx 0 with ⟨t, ht_le, _, ht⟩
  have hx_mem : x ∈ uCell n x := ⟨hx.1, fun _ _ _ => ⟨id, id⟩⟩
  have hxt := ht x hx_mem
  simp only [Nat.cast_zero, zero_mul, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    dotC, Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero] at hxt
  let a : ℝ := Real.cos (((min (t + 2) n : ℕ) : ℝ) * Real.pi / n)
  let b : ℝ := Real.cos ((t : ℝ) * Real.pi / n)
  have ht_le_n : t ≤ n := by omega
  have ha_le_b : a ≤ b := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · have : ((min (t + 2) n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.min_le_right (t + 2) n
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]; nlinarith [Real.pi_pos]
    · have : (t : ℝ) ≤ ((min (t + 2) n : ℕ) : ℝ) := by exact_mod_cast (show t ≤ min (t + 2) n by omega)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this Real.pi_pos.le) (by positivity)
  refine ⟨a, b, ha_le_b, ?_, fun z hz => ?_⟩
  · let α : ℝ := (t : ℝ) * Real.pi / n
    let β : ℝ := ((min (t + 2) n : ℕ) : ℝ) * Real.pi / n
    have hα0 : 0 ≤ α := by positivity
    have hαpi : α ≤ Real.pi := by
      have : (t : ℝ) ≤ n := by exact_mod_cast ht_le_n
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]; nlinarith [Real.pi_pos]
    have hα_sq : α ^ 2 / 8 ≤ δ' := by
      calc α ^ 2 / 8 ≤ 1 - Real.cos α := one_sub_cos_ge_eighth_sq hα0 hαpi
        _ ≤ 1 - x.re := by linarith [hxt.2]
        _ ≤ δ' := hδ'
    have hα_le : α ≤ 3 * Real.sqrt δ' := by
      have hsq : α ^ 2 ≤ (3 * Real.sqrt δ') ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hδ'0]; linarith
      nlinarith [Real.sqrt_nonneg δ']
    have hβ_sub : 0 ≤ β - α ∧ β - α ≤ 2 * Real.pi / n := by
      have h1 : (t : ℝ) ≤ ((min (t + 2) n : ℕ) : ℝ) := by exact_mod_cast (show t ≤ min (t + 2) n by omega)
      have h2 : ((min (t + 2) n : ℕ) : ℝ) ≤ (t : ℝ) + 2 := by exact_mod_cast Nat.min_le_left (t + 2) n
      have hsub_eq : β - α = (((min (t + 2) n : ℕ) : ℝ) - t) * Real.pi / n := by simp only [α, β]; ring
      constructor
      · rw [hsub_eq]; exact div_nonneg (mul_nonneg (by linarith) Real.pi_pos.le) (by positivity)
      · rw [hsub_eq]; exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
    have hcos_sub : b - a = 2 * Real.sin ((β + α) / 2) * Real.sin ((β - α) / 2) := by
      change Real.cos α - Real.cos β = _
      have := Real.cos_sub_cos α β
      rw [this]
      have h1 : (α + β) / 2 = (β + α) / 2 := by ring
      have h2 : (α - β) / 2 = -((β - α) / 2) := by ring
      rw [h1, h2, Real.sin_neg]; ring
    rw [hcos_sub]
    have hs1 : Real.sin ((β + α) / 2) ≤ (β + α) / 2 := Real.sin_le (by linarith)
    have hs2 : Real.sin ((β - α) / 2) ≤ (β - α) / 2 := Real.sin_le (by linarith)
    have hs1_nn : 0 ≤ Real.sin ((β + α) / 2) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      have hβpi : β ≤ Real.pi := by
        have : ((min (t + 2) n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.min_le_right (t + 2) n
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]; nlinarith [Real.pi_pos]
      linarith
    have hs2_nn : 0 ≤ Real.sin ((β - α) / 2) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
      have : 2 * Real.pi / n ≤ Real.pi := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]; nlinarith [Real.pi_pos]
      linarith
    have hba_le : (β + α) / 2 ≤ 3 * Real.sqrt δ' + 2 * Real.pi / n := by linarith
    have hprod : 2 * Real.sin ((β + α) / 2) * Real.sin ((β - α) / 2) ≤
        2 * ((β + α) / 2) * ((β - α) / 2) := by nlinarith
    have hprod2 : 2 * ((β + α) / 2) * ((β - α) / 2) = (β - α) * ((β + α) / 2) := by ring
    rw [hprod2] at hprod
    calc 2 * Real.sin ((β + α) / 2) * Real.sin ((β - α) / 2)
        ≤ (β - α) * ((β + α) / 2) := hprod
      _ ≤ (2 * Real.pi / n) * (3 * Real.sqrt δ' + 2 * Real.pi / n) := by
          exact mul_le_mul hβ_sub.2 hba_le (by linarith) (by positivity)
  · have hzt := ht z hz
    simp only [Nat.cast_zero, zero_mul, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      dotC, Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero] at hzt
    exact hzt

private lemma zero_mem_interior_uPoly {n : ℕ} (hn : 10 ^ 8 ≤ n) :
    (0 : ℂ) ∈ interior (uPoly n) := by
  have hv0 : uVert n 0 ∈ uPoly n := subset_convexHull ℝ _ ⟨⟨0, by omega⟩, rfl⟩
  have hv1 : uVert n (n / 3) ∈ uPoly n := subset_convexHull ℝ _ ⟨⟨n / 3, by omega⟩, rfl⟩
  have hv2 : uVert n (2 * (n / 3)) ∈ uPoly n := subset_convexHull ℝ _ ⟨⟨2 * (n / 3), by omega⟩, rfl⟩
  let a := uVert n 0
  let b := uVert n (n / 3)
  let c := uVert n (2 * (n / 3))
  have ha : a = 1 := by simp [a, uVert]
  have hθ1_lo : 2 * Real.pi / 3 - 2 * Real.pi / n ≤ 2 * Real.pi * ((n / 3 : ℕ) : ℝ) / n := by
    have h3nat : n ≤ 3 * (n / 3) + 2 := by omega
    have h3 : (n : ℝ) - 2 ≤ 3 * ((n / 3 : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 3 * ((n / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h3nat
      linarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < n)]
    have : (2 * Real.pi / 3 - 2 * Real.pi / n) * n = 2 * Real.pi * ((n : ℝ) - 3) / 3 := by
      field_simp [show (n : ℝ) ≠ 0 by positivity]
    rw [this]; nlinarith [Real.pi_pos]
  have hθ1_hi : 2 * Real.pi * ((n / 3 : ℕ) : ℝ) / n ≤ 2 * Real.pi / 3 := by
    have h3 : 3 * ((n / 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 3 * (n / 3) ≤ n by omega)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]; nlinarith [Real.pi_pos]
  have hb_re : |b.re - (-1 / 2)| ≤ 2 * Real.pi / n := by
    have hbre : b.re = Real.cos (2 * Real.pi * ((n / 3 : ℕ) : ℝ) / n) := by
      simp only [b, uVert_eq_exp_I, exp_I_re]
    have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    rw [hbre, ← hc]
    exact (Real.abs_cos_sub_cos_le _ _).trans (by rw [abs_le]; constructor <;> linarith)
  have hb_im : |b.im - Real.sqrt 3 / 2| ≤ 2 * Real.pi / n := by
    have hbim : b.im = Real.sin (2 * Real.pi * ((n / 3 : ℕ) : ℝ) / n) := by
      simp only [b, uVert_eq_exp_I, exp_I_im]
    have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [hbim, ← hs]
    exact (Real.abs_sin_sub_sin_le _ _).trans (by rw [abs_le]; constructor <;> linarith)
  have h2mul_pi : 2 * (2 * Real.pi / n) = 4 * Real.pi / n := by ring
  have h2mul_3 : 2 * (2 * Real.pi / 3) = 4 * Real.pi / 3 := by ring
  have hc_re : |c.re - (-1 / 2)| ≤ 4 * Real.pi / n := by
    have hcre : c.re = Real.cos (2 * Real.pi * ((2 * (n / 3) : ℕ) : ℝ) / n) := by
      simp only [c, uVert_eq_exp_I, exp_I_re]
    have hc' : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
      rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
    rw [hcre, ← hc']
    have hmul : 2 * Real.pi * ((2 * (n / 3) : ℕ) : ℝ) / n = 2 * (2 * Real.pi * ((n / 3 : ℕ) : ℝ) / n) := by
      push_cast; ring
    rw [hmul]
    exact (Real.abs_cos_sub_cos_le _ _).trans (by rw [abs_le]; constructor <;> linarith)
  have hc_im : |c.im - (-Real.sqrt 3 / 2)| ≤ 4 * Real.pi / n := by
    have hcim : c.im = Real.sin (2 * Real.pi * ((2 * (n / 3) : ℕ) : ℝ) / n) := by
      simp only [c, uVert_eq_exp_I, exp_I_im]
    have hs' : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
      rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]; ring
    rw [hcim, ← hs']
    have hmul : 2 * Real.pi * ((2 * (n / 3) : ℕ) : ℝ) / n = 2 * (2 * Real.pi * ((n / 3 : ℕ) : ℝ) / n) := by
      push_cast; ring
    rw [hmul]
    exact (Real.abs_sin_sub_sin_le _ _).trans (by rw [abs_le]; constructor <;> linarith)
  have h4pi : 4 * Real.pi / n ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
    have : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.pi_lt_four]
  have h2pi : 2 * Real.pi / n ≤ 1 / 100 := by
    have : 0 ≤ Real.pi / n := by positivity
    linarith
  have hsq3 : (1.7 : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1.8 := by
    constructor <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hbr : -(51 / 100 : ℝ) ≤ b.re ∧ b.re ≤ -(49 / 100) := by
    have := abs_le.mp (hb_re.trans h2pi); constructor <;> linarith
  have hbi : (84 / 100 : ℝ) ≤ b.im ∧ b.im ≤ (91 / 100) := by
    have := abs_le.mp (hb_im.trans h2pi); constructor <;> linarith
  have hcr : -(51 / 100 : ℝ) ≤ c.re ∧ c.re ≤ -(49 / 100) := by
    have := abs_le.mp (hc_re.trans h4pi); constructor <;> linarith
  have hci : -(91 / 100 : ℝ) ≤ c.im ∧ c.im ≤ -(84 / 100) := by
    have := abs_le.mp (hc_im.trans h4pi); constructor <;> linarith
  have hsub : Metric.ball (0 : ℂ) (1 / 4) ⊆ uPoly n := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hwr : -(1 / 4 : ℝ) ≤ w.re ∧ w.re ≤ 1 / 4 := abs_le.mp ((Complex.abs_re_le_norm w).trans hw.le)
    have hwi : -(1 / 4 : ℝ) ≤ w.im ∧ w.im ≤ 1 / 4 := abs_le.mp ((Complex.abs_im_le_norm w).trans hw.le)
    let D : ℝ := cross (b - a) (c - a)
    have hD_pos : (2 : ℝ) ≤ D := by
      have : D = (b.re - 1) * c.im - b.im * (c.re - 1) := by
        unfold D cross; rw [ha]; simp [Complex.sub_re, Complex.sub_im]
      have h1 : (1 : ℝ) ≤ (b.re - 1) * c.im := by nlinarith only [hbr.2, hci.2]
      have h2 : (1 : ℝ) ≤ -b.im * (c.re - 1) := by nlinarith only [hbi.1, hcr.2]
      linarith
    let s : ℝ := cross (w - a) (c - a) / D
    let u : ℝ := cross (b - a) (w - a) / D
    have hs_nn : 0 ≤ s := by
      apply div_nonneg _ (by linarith)
      have : cross (w - a) (c - a) = (w.re - 1) * c.im - w.im * (c.re - 1) := by
        unfold cross; rw [ha]; simp [Complex.sub_re, Complex.sub_im]
      have h1 : (1 / 2 : ℝ) ≤ (w.re - 1) * c.im := by nlinarith only [hwr.2, hci.2]
      have h2 : w.im * (c.re - 1) ≤ 1 / 2 := by nlinarith only [hwi.1, hwi.2, hcr.1, hcr.2]
      linarith
    have hu_nn : 0 ≤ u := by
      apply div_nonneg _ (by linarith)
      have : cross (b - a) (w - a) = (b.re - 1) * w.im - b.im * (w.re - 1) := by
        unfold cross; rw [ha]; simp [Complex.sub_re, Complex.sub_im]
      have h1 : (1 / 2 : ℝ) ≤ -b.im * (w.re - 1) := by nlinarith only [hbi.1, hwr.2]
      have h2 : -(1 / 2 : ℝ) ≤ (b.re - 1) * w.im := by nlinarith only [hbr.1, hbr.2, hwi.1, hwi.2]
      linarith
    have hsu_le : s + u ≤ 1 := by
      have hnum : cross (w - a) (c - a) + cross (b - a) (w - a) ≤ D := by
        have h1 : D - (cross (w - a) (c - a) + cross (b - a) (w - a)) =
            (b.re - w.re) * (c.im - w.im) - (b.im - w.im) * (c.re - w.re) := by
          unfold D cross; rw [ha]; simp [Complex.sub_re, Complex.sub_im]; ring
        have ha1 : 0 ≤ (b.re - w.re) * (c.im - w.im) := by nlinarith only [hbr.2, hwr.1, hci.2, hwi.1]
        have ha2 : (b.im - w.im) * (c.re - w.re) ≤ 0 := by nlinarith only [hbi.1, hwi.2, hcr.2, hwr.1]
        linarith
      have : s + u = (cross (w - a) (c - a) + cross (b - a) (w - a)) / D := by
        simp only [s, u]; ring
      rw [this, div_le_one (by linarith)]; exact hnum
    have hweq : w = (1 - s - u) • a + (s + u) •
        (if hsu : s + u = 0 then b else (s / (s + u)) • b + (u / (s + u)) • c) := by
      by_cases hsu : s + u = 0
      · rw [dif_pos hsu]
        have hs0 : s = 0 := by linarith
        have hu0 : u = 0 := by linarith
        have hcr1 : cross (w - a) (c - a) = 0 := (div_eq_zero_iff.mp hs0).resolve_right (by linarith)
        have hcr2 : cross (b - a) (w - a) = 0 := (div_eq_zero_iff.mp hu0).resolve_right (by linarith)
        have hwa : w = a := by
          apply Complex.ext
          · have hmul : D * (w - a).re = 0 := by
              unfold D cross at hcr1 hcr2 ⊢
              linear_combination (b - a).re * hcr1 + (c - a).re * hcr2
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by linarith))
          · have hmul : D * (w - a).im = 0 := by
              unfold D cross at hcr1 hcr2 ⊢
              linear_combination (b - a).im * hcr1 + (c - a).im * hcr2
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by linarith))
        rw [hwa, hs0, hu0]; simp
      · rw [dif_neg hsu, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsu,
          mul_div_cancel₀ _ hsu]
        have hDne : D ≠ 0 := by linarith
        apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, s, u]
          field_simp [hDne]; simp only [D, cross, Complex.sub_re, Complex.sub_im]; ring
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, s, u]
          field_simp [hDne]; simp only [D, cross, Complex.sub_re, Complex.sub_im]; ring
    rw [hweq]
    have hmid : (if hsu : s + u = 0 then b else (s / (s + u)) • b + (u / (s + u)) • c) ∈ uPoly n := by
      by_cases hsu : s + u = 0
      · rw [dif_pos hsu]; exact hv1
      · rw [dif_neg hsu]
        exact (convex_convexHull ℝ _) hv1 hv2 (div_nonneg hs_nn (by linarith))
          (div_nonneg hu_nn (by linarith)) (by field_simp [hsu])
    exact (convex_convexHull ℝ _) hv0 hmid (by linarith) (by linarith) (by ring)
  exact interior_maximal hsub Metric.isOpen_ball (by simp [Metric.mem_ball])

/-- **Regime 1** (`‖x‖ ≤ 20000 / n` and `0 ∉ uCell n x`):
step-`⌊n/2⌋` chords pinch `uCell n x` into a strip of width `O(1/n²)`, giving `volume ≤ C / n³`. -/
private lemma regime1_odd_seg_cut {n : ℕ} (hn : 10 ^ 8 ≤ n) {x : ℂ} (hx : x ∈ uCut n)
    (heven : ¬n % 2 = 0)
    (hall_lt : ∀ k < n, dotC x (Complex.exp (Complex.I * ((((2 * k + n / 2 : ℕ) : ℝ) * Real.pi / n : ℝ) : ℂ))) <
      Real.cos (((n / 2 : ℕ) : ℝ) * Real.pi / n))
    (hx_norm_lt : ‖x‖ < Real.cos ((((n / 2) - 1 : ℕ) : ℝ) * Real.pi / n)) :
    ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ uCut n := by
  let q : ℕ := n / 2
  have hodd : 2 * q + 1 = n := by omega
  let r₀ : ℝ := Real.cos ((q : ℝ) * Real.pi / n)
  let udir : ℕ → ℂ := fun k => Complex.exp (Complex.I * ((((2 * k + q : ℕ) : ℝ) * Real.pi / n : ℝ) : ℂ))
  have hr0_sin : r₀ = Real.sin (Real.pi / (2 * n)) := by
    simp only [r₀]; rw [← Real.sin_pi_div_two_sub]; congr 1
    have h1 : (q : ℝ) = ((n : ℝ) - 1) / 2 := by
      have : 2 * (q : ℝ) + 1 = n := by exact_mod_cast hodd
      linarith
    rw [h1]; field_simp [show (n : ℝ) ≠ 0 by positivity]; ring
  intro t ht
  have htx_norm : ‖t • x‖ < Real.cos (((q - 1 : ℕ) : ℝ) * Real.pi / n) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)
      _ = ‖x‖ := one_mul _
      _ < _ := hx_norm_lt
  have h0_in_int : (0 : ℂ) ∈ interior (uPoly n) := zero_mem_interior_uPoly hn
  rw [mem_uCut_iff (by omega)]
  have hcvx_int : Convex ℝ (interior (uPoly n)) := (convex_convexHull ℝ _).interior
  have htx_int : t • x ∈ interior (uPoly n) := by
    have hmem := hcvx_int h0_in_int hx.1 (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1 (by ring)
    simpa [smul_zero, zero_add] using hmem
  refine ⟨htx_int, fun i j hij hcr => ?_⟩
  let d : ℕ := min ((j.val + n - i.val) % n) ((i.val + n - j.val) % n)
  have hd_pos : 1 ≤ d := by
    have h1 : (j.val + n - i.val) % n ≠ 0 := by
      intro h0
      have hi := i.isLt; have hj := j.isLt
      by_cases hlt : i.val < j.val
      · have : (j.val + n - i.val) % n = j.val - i.val := by
          have : j.val + n - i.val = (j.val - i.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have : (j.val + n - i.val) % n = j.val + n - i.val := Nat.mod_eq_of_lt (by omega)
        omega
    have h2 : (i.val + n - j.val) % n ≠ 0 := by
      intro h0
      have hi := i.isLt; have hj := j.isLt
      by_cases hlt : j.val < i.val
      · have : (i.val + n - j.val) % n = i.val - j.val := by
          have : i.val + n - j.val = (i.val - j.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have : (i.val + n - j.val) % n = i.val + n - j.val := Nat.mod_eq_of_lt (by omega)
        omega
    omega
  have hd_le_q : d ≤ q := by
    have hsum : (j.val + n - i.val) % n + (i.val + n - j.val) % n = n := by
      have hi := i.isLt; have hj := j.isLt
      by_cases hlt : i.val < j.val
      · have h1 : (j.val + n - i.val) % n = j.val - i.val := by
          have : j.val + n - i.val = (j.val - i.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (i.val + n - j.val) % n = i.val + n - j.val := Nat.mod_eq_of_lt (by omega)
        omega
      · have hgt : j.val < i.val := by
          have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
        have h1 : (j.val + n - i.val) % n = j.val + n - i.val := Nat.mod_eq_of_lt (by omega)
        have h2 : (i.val + n - j.val) % n = i.val - j.val := by
          have : i.val + n - j.val = (i.val - j.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    omega
  have hpair : ∃ a : ℕ, a < n ∧
      ({uVert n i.val, uVert n j.val} : Set ℂ) = {uVert n a, uVert n (a + d)} := by
    by_cases hle : (j.val + n - i.val) % n ≤ (i.val + n - j.val) % n
    · refine ⟨i.val, i.isLt, ?_⟩
      have hd_eq : d = (j.val + n - i.val) % n := Nat.min_eq_left hle
      have hmod : (i.val + d) % n = j.val := by
        rw [hd_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : i.val + (j.val + n - i.val) = j.val + n := by have := i.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      rw [← uVert_mod (by omega) (i.val + d), hmod]
    · refine ⟨j.val, j.isLt, ?_⟩
      have hd_eq : d = (i.val + n - j.val) % n := Nat.min_eq_right (le_of_not_ge hle)
      have hmod : (j.val + d) % n = i.val := by
        rw [hd_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : j.val + (i.val + n - j.val) = i.val + n := by have := j.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [← uVert_mod (by omega) (j.val + d), hmod, pair_comm]
  rcases hpair with ⟨a, ha_lt, hset⟩
  let ν : ℂ := Complex.exp (Complex.I * ((((2 * a + d : ℕ) : ℝ) * Real.pi / n : ℝ) : ℂ))
  have hν1 : ‖ν‖ = 1 := exp_I_norm _
  have hd_ab := dotC_uVert_exp (by omega : 0 < n) a (a + d)
  have h2a : a + (a + d) = 2 * a + d := by omega
  have hda : dotC (uVert n a) ν = Real.cos ((d : ℝ) * Real.pi / n) := by
    have h1 := hd_ab.1; rw [h2a] at h1
    have hsub : ((a + d : ℕ) : ℝ) - (a : ℝ) = (d : ℝ) := by push_cast; ring
    rw [hsub] at h1; exact h1
  have hdb : dotC (uVert n (a + d)) ν = Real.cos ((d : ℝ) * Real.pi / n) := by
    have h1 := hd_ab.2; rw [h2a] at h1
    have hsub : ((a + d : ℕ) : ℝ) - (a : ℝ) = (d : ℝ) := by push_cast; ring
    rw [hsub] at h1; exact h1
  have hcr_ad : cross (uVert n (a + d) - uVert n a) (t • x - uVert n a) = 0 := by
    have hmem_i : uVert n i.val ∈ ({uVert n a, uVert n (a + d)} : Set ℂ) := hset ▸ mem_insert _ _
    have hmem_j : uVert n j.val ∈ ({uVert n a, uVert n (a + d)} : Set ℂ) :=
      hset ▸ mem_insert_of_mem _ (mem_singleton _)
    have hne_ij : uVert n i.val ≠ uVert n j.val := fun h => hij (uVert_injective (by omega) h)
    rcases hmem_i with hi1 | hi2 <;> rcases hmem_j with hj1 | hj2
    · exact absurd (hi1.trans hj1.symm) hne_ij
    · rw [hi1, hj2] at hcr; exact hcr
    · rw [hi2, hj1] at hcr
      have : cross (uVert n (a + d) - uVert n a) (t • x - uVert n a) =
          -cross (uVert n a - uVert n (a + d)) (t • x - uVert n (a + d)) := by
        unfold cross; simp; ring
      linarith
    · exact absurd (hi2.trans hj2.symm) hne_ij
  have hne_ad : uVert n (a + d) - uVert n a ≠ 0 := by
    intro h0
    have h1 : uVert n ((a + d) % n) = uVert n a := by
      rw [uVert_mod (by omega), sub_eq_zero.mp h0]
    let fi : Fin n := ⟨(a + d) % n, Nat.mod_lt _ (by omega)⟩
    let fj : Fin n := ⟨a, ha_lt⟩
    have h1' : uVert n fi.val = uVert n fj.val := h1
    have h2 : (a + d) % n = a := congrArg Fin.val (uVert_injective (by omega) h1')
    have hlt2n : a + d < 2 * n := by omega
    by_cases hlt : a + d < n
    · rw [Nat.mod_eq_of_lt hlt] at h2; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
  have hdot_tx : dotC (t • x) ν = Real.cos ((d : ℝ) * Real.pi / n) := by
    have hperp : dotC (uVert n (a + d) - uVert n a) ν = 0 := by
      unfold dotC at hda hdb ⊢; simp; linarith
    have hnorm_pos : 0 < (uVert n (a + d) - uVert n a).re ^ 2 + (uVert n (a + d) - uVert n a).im ^ 2 := by
      have : 0 < ‖uVert n (a + d) - uVert n a‖ ^ 2 := by positivity
      rw [Complex.sq_norm, Complex.normSq_apply] at this; nlinarith only [this]
    have hmul : ((uVert n (a + d) - uVert n a).re ^ 2 + (uVert n (a + d) - uVert n a).im ^ 2) *
        dotC (t • x - uVert n a) ν = 0 := by
      unfold dotC at hperp ⊢; unfold cross at hcr_ad
      linear_combination
        ((uVert n (a + d) - uVert n a).re * (t • x - uVert n a).re +
         (uVert n (a + d) - uVert n a).im * (t • x - uVert n a).im) * hperp +
        ((uVert n (a + d) - uVert n a).re * ν.im - (uVert n (a + d) - uVert n a).im * ν.re) * hcr_ad
    have h0' : dotC (t • x - uVert n a) ν = 0 := (mul_eq_zero.mp hmul).resolve_left hnorm_pos.ne'
    unfold dotC at hda h0' ⊢
    simp only [Complex.sub_re, Complex.sub_im] at h0'
    linarith
  by_cases hdq : d = q
  · have hν_eq : ν = udir a := by simp only [ν, udir, hdq]
    have hlt := hall_lt a ha_lt
    have hsm : dotC (t • x) (udir a) = t * dotC x (udir a) := by unfold dotC; simp; ring
    rw [hν_eq, hdq] at hdot_tx
    change dotC (t • x) (udir a) = r₀ at hdot_tx
    rw [hsm] at hdot_tx
    have hr0_pos : 0 < r₀ := by
      rw [hr0_sin]; exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)]
          have hnR : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith only [hnR, Real.pi_pos])
    change dotC x (udir a) < r₀ at hlt
    rcases le_or_gt (dotC x (udir a)) 0 with hd | hd <;>
      nlinarith only [ht.1, ht.2, hlt, hdot_tx, hr0_pos, hd]
  · have hd_le : d ≤ q - 1 := by omega
    have hcos_ge : Real.cos (((q - 1 : ℕ) : ℝ) * Real.pi / n) ≤ Real.cos ((d : ℝ) * Real.pi / n) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      · have : ((q - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show q - 1 ≤ n by omega)
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]; nlinarith only [this, Real.pi_pos]
      · have : (d : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hd_le
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this Real.pi_pos.le) (by positivity)
    have hle := (abs_le.mp (abs_dotC_le_mul_norm (t • x) ν)).2
    rw [hν1, mul_one, hdot_tx] at hle
    linarith

lemma regime1_area_le {n : ℕ} (hn : 10 ^ 8 ≤ n) {x : ℂ} (hx : x ∈ uCut n)
    (h0 : (0 : ℂ) ∉ uCell n x) (hr : ‖x‖ ≤ 20000 / (n : ℝ)) :
    volume (uCell n x) ≤ ENNReal.ofReal (10 ^ 7 / (n : ℝ) ^ 3) := by
  let q : ℕ := n / 2
  let r₀ : ℝ := Real.cos ((q : ℝ) * Real.pi / n)
  let udir : ℕ → ℂ := fun k => Complex.exp (Complex.I * ((((2 * k + q : ℕ) : ℝ) * Real.pi / n : ℝ) : ℂ))
  have hudir_norm : ∀ k, ‖udir k‖ = 1 := fun k => exp_I_norm _
  have havoid : ∀ z ∈ uCut n, ∀ k : ℕ, dotC z (udir k) ≠ r₀ := by
    intro z hz k
    exact parallel_chord_avoid (by omega) hz (2 * k + q) q (by omega) (by omega) (by omega)
  have hr0_nn : 0 ≤ r₀ := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · linarith [Real.pi_pos, show (0 : ℝ) ≤ (q : ℝ) * Real.pi / n by positivity]
    · have hq2 : 2 * (q : ℝ) ≤ n := by exact_mod_cast (show 2 * q ≤ n by omega)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
      nlinarith [Real.pi_pos]
  -- Step 1: Show ∃ k₀ < n, r₀ < dotC x (udir k₀)
  have hex_pos : ∃ k₀ < n, r₀ < dotC x (udir k₀) := by
    by_contra hall; push_neg at hall
    have hall_lt : ∀ k < n, dotC x (udir k) < r₀ :=
      fun k hk => lt_of_le_of_ne (hall k hk) (havoid x hx k)
    by_cases heven : n % 2 = 0
    · have hr0_eq : r₀ = 0 := by
        simp only [r₀]
        have hqn : (q : ℝ) * Real.pi / n = Real.pi / 2 := by
          have : 2 * (q : ℝ) = n := by exact_mod_cast (show 2 * q = n by omega)
          field_simp [show (n : ℝ) ≠ 0 by positivity]; linarith
        rw [hqn, Real.cos_pi_div_two]
      have h1 := hall_lt 0 (by omega)
      have h2 := hall_lt q (by omega)
      have hneg : udir q = -udir 0 := by
        simp only [udir]
        have hargR : ((2 * q + q : ℕ) : ℝ) * Real.pi / n =
            ((2 * 0 + q : ℕ) : ℝ) * Real.pi / n + Real.pi := by
          have h2q : 2 * (q : ℝ) = n := by exact_mod_cast (show 2 * q = n by omega)
          have hnR : (n : ℝ) ≠ 0 := by positivity
          push_cast; field_simp [hnR]; nlinarith [Real.pi_pos]
        have harg : ((((2 * q + q : ℕ) : ℝ) * Real.pi / n : ℝ) : ℂ) =
            ((((2 * 0 + q : ℕ) : ℝ) * Real.pi / n : ℝ) : ℂ) + (Real.pi : ℂ) := by
          exact_mod_cast hargR
        rw [harg, mul_add, Complex.exp_add, show Complex.I * Real.pi = Real.pi * Complex.I by ring,
          Complex.exp_pi_mul_I, mul_neg_one]
      rw [hneg] at h2
      have hdot_neg : dotC x (-udir 0) = -dotC x (udir 0) := by unfold dotC; simp; ring
      linarith
    · have hodd : 2 * q + 1 = n := by omega
      have hr0_sin : r₀ = Real.sin (Real.pi / (2 * n)) := by
        simp only [r₀]
        rw [← Real.sin_pi_div_two_sub]
        congr 1
        have h1 : (q : ℝ) = ((n : ℝ) - 1) / 2 := by
          have : 2 * (q : ℝ) + 1 = n := by exact_mod_cast hodd
          linarith
        rw [h1]; field_simp [show (n : ℝ) ≠ 0 by positivity]; ring
      have hx_norm_lt : ‖x‖ < Real.cos (((q - 1 : ℕ) : ℝ) * Real.pi / n) := by
        have hcos_pin : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / n) := by
          have h1 : Real.pi / n ≤ Real.pi / 3 :=
            div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n))
          have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) h1
          rwa [Real.cos_pi_div_three] at h2
        have hnorm_le : ‖x‖ * Real.cos (Real.pi / n) ≤ r₀ := by
          by_cases hx0 : x = 0
          · rw [hx0, norm_zero, zero_mul]; exact hr0_nn
          · let φ : ℝ := Complex.arg x
            let m : ℤ := round ((φ * (n : ℝ) / Real.pi - (q : ℝ)) / 2)
            let k : ℕ := (m % (n : ℤ)).toNat
            have hk_lt : k < n := Int.toNat_lt (Int.emod_nonneg _ (by omega)) |>.mpr
              (Int.emod_lt_of_pos _ (by omega))
            have hlt := hall_lt k hk_lt
            have heq_u : udir k = Complex.exp (Complex.I * (((2 * (m : ℝ) + q) * Real.pi / n : ℝ) : ℂ)) := by
              simp only [udir]
              rw [Complex.exp_eq_exp_iff_exists_int]
              refine ⟨-(m / (n : ℤ)), ?_⟩
              have hk_eq : (k : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
              have hdiv : (k : ℤ) + (n : ℤ) * (m / (n : ℤ)) = m := by
                rw [hk_eq]; exact Int.emod_add_mul_ediv m n
              have hdivC : (k : ℂ) = (m : ℂ) - (n : ℂ) * ((m / (n : ℤ) : ℤ) : ℂ) := by
                have : (k : ℂ) + (n : ℂ) * ((m / (n : ℤ) : ℤ) : ℂ) = (m : ℂ) := by exact_mod_cast hdiv
                linear_combination this
              have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
              push_cast; rw [hdivC]; field_simp [hnC]; ring
            let ψ : ℝ := (2 * (m : ℝ) + q) * Real.pi / n
            have hdiff : |φ - ψ| ≤ Real.pi / n := by
              have hround := abs_sub_round ((φ * (n : ℝ) / Real.pi - (q : ℝ)) / 2)
              have h1 : φ - ψ = ((φ * (n : ℝ) / Real.pi - (q : ℝ)) / 2 - (m : ℝ)) * (2 * Real.pi / n) := by
                simp only [ψ]; field_simp [Real.pi_pos.ne', show (n : ℝ) ≠ 0 by positivity]; ring
              have h2pin : 0 < 2 * Real.pi / n := div_pos (by positivity) (by positivity)
              rw [h1, abs_mul, abs_of_pos h2pin]
              have : (1 / 2 : ℝ) * (2 * Real.pi / n) = Real.pi / n := by ring
              nlinarith
            have hdot_eq : dotC x (udir k) = ‖x‖ * Real.cos (φ - ψ) := by
              have hpol : x = ((‖x‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
                have := Complex.norm_mul_exp_arg_mul_I x
                rw [mul_comm (φ : ℂ) Complex.I] at this; exact this.symm
              have hxre : x.re = ‖x‖ * Real.cos φ := by
                conv_lhs => rw [hpol]
                simp [Complex.mul_re]
              have hxim : x.im = ‖x‖ * Real.sin φ := by
                conv_lhs => rw [hpol]
                simp [Complex.mul_im]
              rw [heq_u]
              unfold dotC
              rw [hxre, hxim, exp_I_re, exp_I_im, Real.cos_sub]
              ring
            have hcos_ge : Real.cos (Real.pi / n) ≤ Real.cos (φ - ψ) := by
              rw [← Real.cos_abs (φ - ψ)]
              exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
                (by have : Real.pi / n ≤ Real.pi := div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ n)); linarith)
                hdiff
            rw [hdot_eq] at hlt
            nlinarith [norm_nonneg x]
        have hcos_qm1 : Real.cos (((q - 1 : ℕ) : ℝ) * Real.pi / n) = Real.sin (3 * Real.pi / (2 * n)) := by
          rw [← Real.sin_pi_div_two_sub]; congr 1
          have h1 : ((q - 1 : ℕ) : ℝ) = ((n : ℝ) - 3) / 2 := by
            have : 2 * (q - 1) + 3 = n := by omega
            have h' : 2 * ((q - 1 : ℕ) : ℝ) + 3 = n := by exact_mod_cast this
            linarith
          rw [h1]; field_simp [show (n : ℝ) ≠ 0 by positivity]; ring
        rw [hcos_qm1]
        have hs1 : r₀ ≤ Real.pi / (2 * n) := by rw [hr0_sin]; exact Real.sin_le (by positivity)
        have hcos9 : (9 / 10 : ℝ) ≤ Real.cos (Real.pi / n) := by
          have h1 := one_sub_cos_le_half_sq (Real.pi / n)
          have h2 : Real.pi / n ≤ 1 / 10 := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
            have : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
            linarith [Real.pi_lt_four]
          have h3 : (0 : ℝ) ≤ Real.pi / n := by positivity
          nlinarith
        have hs3 : 3 * Real.pi / (2 * n) / 2 ≤ Real.sin (3 * Real.pi / (2 * n)) := by
          apply sin_ge_half_mul (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith [Real.pi_pos]
        have hpin_pos : 0 < Real.pi / n := div_pos Real.pi_pos (by positivity)
        nlinarith [show 3 * Real.pi / (2 * n) / 2 = (3 / 4 : ℝ) * (Real.pi / n) by ring,
          show Real.pi / (2 * n) = (1 / 2 : ℝ) * (Real.pi / n) by ring]
      have hseg_cut : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ uCut n :=
        regime1_odd_seg_cut hn hx heven hall_lt hx_norm_lt
      -- Segment [0, x] is connected and contained in uCut n, so 0 ∈ connectedComponentIn (uCut n) x = uCell n x!
      have hconn : IsPreconnected ((fun t : ℝ => t • x) '' Icc 0 1) :=
        isPreconnected_Icc.image _ (by fun_prop)
      have hsub : (fun t : ℝ => t • x) '' Icc 0 1 ⊆ uCut n := by
        rintro _ ⟨t, ht, rfl⟩; exact hseg_cut t ht
      have hx_in : x ∈ (fun t : ℝ => t • x) '' Icc 0 1 := ⟨1, ⟨by norm_num, le_rfl⟩, one_smul ℝ x⟩
      have h0_in : (0 : ℂ) ∈ (fun t : ℝ => t • x) '' Icc 0 1 := ⟨0, ⟨le_rfl, by norm_num⟩, zero_smul ℝ x⟩
      have h0_cc := hconn.subset_connectedComponentIn hx_in hsub h0_in
      rw [connectedComponentIn_uCut_eq_uCell (by omega) hx] at h0_cc
      exact h0 h0_cc
  -- Step 2: From k₀ with dotC x (udir k₀) > r₀, show dotC x (udir (k₀ + q)) < r₀!
  rcases hex_pos with ⟨k₀, hk₀_lt, hk₀_gt⟩
  have hkq_lt : dotC x (udir (k₀ + q)) < r₀ := by
    have hdiff_norm : ‖udir (k₀ + q) + udir k₀‖ ≤ Real.pi / n := by
      let a : ℝ := ((2 * q : ℕ) : ℝ) * Real.pi / n
      have hmul : udir (k₀ + q) = Complex.exp (Complex.I * (a : ℂ)) * udir k₀ := by
        simp only [udir, a, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hmul, show Complex.exp (Complex.I * (a : ℂ)) * udir k₀ + udir k₀ =
        (Complex.exp (Complex.I * (a : ℂ)) + 1) * udir k₀ by ring,
        norm_mul, hudir_norm, mul_one]
      have h1 : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
        rw [mul_comm, Complex.exp_pi_mul_I]
      rw [show Complex.exp (Complex.I * (a : ℂ)) + 1 =
        Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (Real.pi : ℂ)) by
          rw [h1]; ring]
      have hab : ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (Real.pi : ℂ))‖ ≤ |a - Real.pi| := by
        have hsq : ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (Real.pi : ℂ))‖ ^ 2 ≤ (a - Real.pi) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, exp_I_re, exp_I_im]
          have hid : (Real.cos a - Real.cos Real.pi) * (Real.cos a - Real.cos Real.pi) +
              (Real.sin a - Real.sin Real.pi) * (Real.sin a - Real.sin Real.pi) = 2 * (1 - Real.cos (a - Real.pi)) := by
            rw [Real.cos_sub]
            nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq Real.pi]
          rw [hid]; linarith [one_sub_cos_le_half_sq (a - Real.pi)]
        nlinarith [norm_nonneg (Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (Real.pi : ℂ))),
          sq_abs (a - Real.pi), abs_nonneg (a - Real.pi)]
      refine hab.trans ?_
      have h2q_lo : (n : ℝ) - 1 ≤ ((2 * q : ℕ) : ℝ) := by
        have hnat : n ≤ 2 * q + 1 := by omega
        have hreal : (n : ℝ) ≤ ((2 * q : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      have h2q_hi : ((2 * q : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * q ≤ n by omega)
      have ha_le : a ≤ Real.pi := by
        simp only [a]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]; nlinarith [Real.pi_pos]
      have ha_ge : Real.pi - Real.pi / n ≤ a := by
        simp only [a]; rw [le_div_iff₀ (by positivity : (0 : ℝ) < n)]
        have : (Real.pi - Real.pi / n) * n = ((n : ℝ) - 1) * Real.pi := by
          field_simp [show (n : ℝ) ≠ 0 by positivity]
        rw [this]; nlinarith [Real.pi_pos]
      rw [abs_le]; constructor <;> linarith
    by_cases heven : n % 2 = 0
    · have hneg : udir (k₀ + q) = -udir k₀ := by
        simp only [udir]
        have hargR : ((2 * (k₀ + q) + q : ℕ) : ℝ) * Real.pi / n =
            ((2 * k₀ + q : ℕ) : ℝ) * Real.pi / n + Real.pi := by
          have h2q : 2 * (q : ℝ) = n := by exact_mod_cast (show 2 * q = n by omega)
          have hnR : (n : ℝ) ≠ 0 := by positivity
          push_cast; field_simp [hnR]; nlinarith [Real.pi_pos]
        have harg : ((((2 * (k₀ + q) + q : ℕ) : ℝ) * Real.pi / n : ℝ) : ℂ) =
            ((((2 * k₀ + q : ℕ) : ℝ) * Real.pi / n : ℝ) : ℂ) + (Real.pi : ℂ) := by
          exact_mod_cast hargR
        rw [harg, mul_add, Complex.exp_add, show Complex.I * Real.pi = Real.pi * Complex.I by ring,
          Complex.exp_pi_mul_I, mul_neg_one]
      rw [hneg]
      have : dotC x (-udir k₀) = -dotC x (udir k₀) := by unfold dotC; simp; ring
      linarith
    · have hdot_add : dotC x (udir (k₀ + q)) + dotC x (udir k₀) = dotC x (udir (k₀ + q) + udir k₀) := by
        unfold dotC; simp; ring
      have h1 := (abs_le.mp (abs_dotC_le_mul_norm x (udir (k₀ + q) + udir k₀))).2
      have h2 : ‖x‖ * ‖udir (k₀ + q) + udir k₀‖ ≤ (20000 / (n : ℝ)) * (Real.pi / n) :=
        mul_le_mul hr hdiff_norm (norm_nonneg _) (by positivity)
      have hr0_ge : Real.pi / (4 * n) ≤ r₀ := by
        have hodd : 2 * q + 1 = n := by omega
        have hr0_sin : r₀ = Real.sin (Real.pi / (2 * n)) := by
          simp only [r₀]; rw [← Real.sin_pi_div_two_sub]; congr 1
          have h1' : (q : ℝ) = ((n : ℝ) - 1) / 2 := by
            have : 2 * (q : ℝ) + 1 = n := by exact_mod_cast hodd
            linarith
          rw [h1']; field_simp [show (n : ℝ) ≠ 0 by positivity]; ring
        rw [hr0_sin]
        have hle_pi2 : Real.pi / (2 * n) ≤ Real.pi / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hnb : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith only [hnb, Real.pi_pos]
        have hsin := sin_ge_half_mul (show 0 ≤ Real.pi / (2 * n) by positivity) hle_pi2
        have h4 : Real.pi / (2 * n) / 2 = Real.pi / (4 * n) := by ring
        linarith
      have hn_big : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
      have hsmall : (20000 / (n : ℝ)) * (Real.pi / n) < 2 * (Real.pi / (4 * n)) := by
        have hpin : 0 < Real.pi / n := div_pos Real.pi_pos (by positivity)
        have : 2 * (Real.pi / (4 * n)) = (1 / 2 : ℝ) * (Real.pi / n) := by ring
        rw [this]
        have hlt : 20000 / (n : ℝ) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
        nlinarith
      linarith
  have hex_trans : ∃ k : ℕ, r₀ < dotC x (udir k) ∧ dotC x (udir (k + 1)) < r₀ := by
    let T : Finset ℕ := (Finset.Icc k₀ (k₀ + q)).filter (fun j => r₀ < dotC x (udir j))
    have hT_ne : T.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hk₀_gt⟩⟩
    let k := T.max' hT_ne
    have hk_mem := Finset.max'_mem T hT_ne
    have hk_icc := (Finset.mem_filter.mp hk_mem).1
    have hk_gt := (Finset.mem_filter.mp hk_mem).2
    have hk_lt_end : k < k₀ + q := by
      have hle := (Finset.mem_Icc.mp hk_icc).2
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso; rw [h] at hk_gt; linarith
    refine ⟨k, hk_gt, ?_⟩
    have hnot : ¬ (r₀ < dotC x (udir (k + 1))) := by
      intro hgt
      have hmem : k + 1 ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk_icc).1; omega, by omega⟩, hgt⟩
      have := Finset.le_max' T (k + 1) hmem; omega
    exact lt_of_le_of_ne (le_of_not_gt hnot) (havoid x hx (k + 1))
  rcases hex_trans with ⟨k, hk_gt, hk1_lt⟩
  have hcell_strip : ∀ z ∈ uCell n x,
      dotC z (udir k) ∈ Icc r₀ (r₀ + (20032 / (n : ℝ)) * (2 * Real.pi / n)) := by
    intro z hz
    have hcell_sub := uCell_subset_uCut (by omega) hx
    have hseg : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • x + u • z ∈ uCut n := fun u hu =>
      hcell_sub (uCell_convex n x ⟨hx.1, fun _ _ _ => ⟨id, id⟩⟩ hz (by linarith [hu.2]) hu.1 (by ring))
    have hzk : r₀ < dotC z (udir k) := by
      by_contra hle; push_neg at hle
      let g : ℝ → ℝ := fun u => dotC ((1 - u) • x + u • z) (udir k)
      have hcont : ContinuousOn g (Icc 0 1) := by unfold g dotC; fun_prop
      have hivt : r₀ ∈ g '' Icc 0 1 := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont
        ⟨by simp [g]; exact hle, by simp [g]; exact hk_gt.le⟩
      rcases hivt with ⟨u, hu, hgu⟩
      exact havoid _ (hseg u hu) k hgu
    have hzk1 : dotC z (udir (k + 1)) < r₀ := by
      by_contra hge; push_neg at hge
      let g : ℝ → ℝ := fun u => dotC ((1 - u) • x + u • z) (udir (k + 1))
      have hcont : ContinuousOn g (Icc 0 1) := by unfold g dotC; fun_prop
      have hivt : r₀ ∈ g '' Icc 0 1 := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont
        ⟨by simp [g]; exact hk1_lt.le, by simp [g]; exact hge⟩
      rcases hivt with ⟨u, hu, hgu⟩
      exact havoid _ (hseg u hu) (k + 1) hgu
    have hznorm : ‖z‖ ≤ 20032 / (n : ℝ) := by
      have hd := cell_diam_le (by omega) hx z x hz ⟨hx.1, fun _ _ _ => ⟨id, id⟩⟩
      have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - x) x
      have hsum : 32 / (n : ℝ) + 20000 / (n : ℝ) = 20032 / (n : ℝ) := by ring
      linarith
    have hudiff : ‖udir k - udir (k + 1)‖ ≤ 2 * Real.pi / n := by
      have hmul : udir (k + 1) = Complex.exp (Complex.I * ((2 * Real.pi / n : ℝ) : ℂ)) * udir k := by
        simp only [udir, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hmul, show udir k - Complex.exp (Complex.I * ((2 * Real.pi / n : ℝ) : ℂ)) * udir k =
        (1 - Complex.exp (Complex.I * ((2 * Real.pi / n : ℝ) : ℂ))) * udir k by ring,
        norm_mul, hudir_norm, mul_one]
      let a : ℝ := 2 * Real.pi / n
      have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * (a : ℂ))‖ ^ 2 ≤ a ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, exp_I_re, exp_I_im]
        have hid : (1 - Real.cos a) * (1 - Real.cos a) + (0 - Real.sin a) * (0 - Real.sin a) =
            2 * (1 - Real.cos a) := by nlinarith [Real.sin_sq_add_cos_sq a]
        rw [hid]; linarith [one_sub_cos_le_half_sq a]
      have ha_nn : 0 ≤ a := by positivity
      nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (Complex.I * (a : ℂ)))]
    have hdiff_dot : dotC z (udir k) - dotC z (udir (k + 1)) = dotC z (udir k - udir (k + 1)) := by
      unfold dotC; simp; ring
    have hbd := (abs_le.mp (abs_dotC_le_mul_norm z (udir k - udir (k + 1)))).2
    have hprod : ‖z‖ * ‖udir k - udir (k + 1)‖ ≤ (20032 / (n : ℝ)) * (2 * Real.pi / n) :=
      mul_le_mul hznorm hudiff (norm_nonneg _) (by positivity)
    exact ⟨hzk.le, by linarith⟩
  -- Apply volume_strip_inter_le with e₁ = udir k and e₂ = I * udir k!
  let e₁ : ℂ := udir k
  let e₂ : ℂ := Complex.I * udir k
  have hcr12 : cross e₁ e₂ = 1 := by
    unfold cross e₁ e₂
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, zero_add]
    have h1 := Complex.sq_norm (udir k)
    rw [hudir_norm, Complex.normSq_apply] at h1; nlinarith
  have hstrip2 : ∀ z ∈ uCell n x, dotC z e₂ ∈ Icc (dotC x e₂ - 32 / (n : ℝ)) (dotC x e₂ + 32 / (n : ℝ)) := by
    intro z hz
    have hd := cell_diam_le (by omega) hx z x hz ⟨hx.1, fun _ _ _ => ⟨id, id⟩⟩
    have he2_norm : ‖e₂‖ = 1 := by simp [e₂, hudir_norm]
    have hsub : dotC z e₂ - dotC x e₂ = dotC (z - x) e₂ := by unfold dotC; simp; ring
    have hbd := abs_dotC_le_mul_norm (z - x) e₂
    rw [he2_norm, mul_one, ← hsub, abs_le] at hbd
    exact ⟨by linarith, by linarith⟩
  have hvol := volume_strip_inter_le (K := uCell n x) (e₁ := e₁) (e₂ := e₂)
    (by rw [hcr12]; norm_num)
    (by linarith [show (0 : ℝ) ≤ (20032 / (n : ℝ)) * (2 * Real.pi / n) by positivity])
    (by linarith [show (0 : ℝ) ≤ 32 / n by positivity])
    hcell_strip hstrip2
  refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hcr12, abs_one, div_one]
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hn_pos : (0 : ℝ) < n := by positivity
  have heq : (r₀ + 20032 / (n : ℝ) * (2 * Real.pi / n) - r₀) *
      (dotC x e₂ + 32 / (n : ℝ) - (dotC x e₂ - 32 / (n : ℝ))) =
      (20032 * 128 * Real.pi) / (n : ℝ) ^ 3 := by ring
  rw [heq]
  have hconst : 20032 * 128 * Real.pi ≤ 10 ^ 7 := by
    -- Wait: 20032 * 128 * 3.15 = 8,076,902 < 10^7!!
    linarith [Real.pi_lt_d2]
  exact div_le_div_of_nonneg_right hconst (by positivity)

/-- **Regime 5b** (`|θ_x| ≤ π/n` and `δ = 1 - ‖x‖ ≤ 10 / n²`):
`x`-width `≤ O(1/n²)` and `diam ≤ 32/n` give `volume ≤ C / n³`. -/
lemma regime5b_area_le {n : ℕ} (hn : 10 ^ 8 ≤ n) {x : ℂ} (hx : x ∈ uCut n)
    {θ : ℝ} (hθ : |θ| ≤ Real.pi / n)
    (hx_pol : x = ((‖x‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    (hδ : 1 - ‖x‖ ≤ 10 / (n : ℝ) ^ 2) :
    volume (uCell n x) ≤ ENNReal.ofReal (10 ^ 5 / (n : ℝ) ^ 3) := by
  have hxre : x.re = ‖x‖ * Real.cos θ := by
    rw [hx_pol, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_comm Complex.I,
      Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have h1mx : 1 - x.re ≤ 16 / (n : ℝ) ^ 2 := by
    have hcos := one_sub_cos_le_half_sq θ
    have hθ2 : θ ^ 2 ≤ (Real.pi / n) ^ 2 := by
      nlinarith [sq_abs θ, abs_nonneg θ]
    have hnorm_le : ‖x‖ ≤ 1 := (uCut_norm_lt_one hx).le
    have hpi4 : Real.pi ^ 2 / 2 ≤ 6 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h1 : 1 - Real.cos θ ≤ 6 / (n : ℝ) ^ 2 := by
      calc 1 - Real.cos θ ≤ θ ^ 2 / 2 := hcos
        _ ≤ (Real.pi / n) ^ 2 / 2 := by linarith
        _ = (Real.pi ^ 2 / 2) / (n : ℝ) ^ 2 := by ring
        _ ≤ 6 / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hpi4 (by positivity)
    have h2 : 1 - x.re = (1 - ‖x‖) + ‖x‖ * (1 - Real.cos θ) := by rw [hxre]; ring
    have hsum : 10 / (n : ℝ) ^ 2 + 6 / (n : ℝ) ^ 2 = 16 / (n : ℝ) ^ 2 := by ring
    nlinarith [norm_nonneg x, Real.cos_le_one θ]
  rcases cell_xwidth_le (by omega) hx (by positivity) h1mx with ⟨a, b, hab, hba, hstrip1⟩
  have hstrip2 : ∀ z ∈ uCell n x, dotC z Complex.I ∈ Icc (x.im - 32 / (n : ℝ)) (x.im + 32 / (n : ℝ)) := by
    intro z hz
    have hd := cell_diam_le (by omega) hx z x hz ⟨hx.1, fun _ _ _ => ⟨id, id⟩⟩
    have him : |z.im - x.im| ≤ 32 / (n : ℝ) := by
      have : |z.im - x.im| = |(z - x).im| := by simp
      rw [this]; exact (Complex.abs_im_le_norm (z - x)).trans hd
    have hdot : dotC z Complex.I = z.im := by unfold dotC; simp
    rw [hdot]; rw [abs_le] at him; exact ⟨by linarith, by linarith⟩
  have hcr : cross (1 : ℂ) Complex.I = 1 := by unfold cross; simp
  have hstrip1' : ∀ z ∈ uCell n x, dotC z (1 : ℂ) ∈ Icc a b := by
    intro z hz; have : dotC z 1 = z.re := by unfold dotC; simp
    rw [this]; exact hstrip1 z hz
  have hvol := volume_strip_inter_le (K := uCell n x) (e₁ := 1) (e₂ := Complex.I)
    (by rw [hcr]; norm_num) hab (by linarith [show (0 : ℝ) ≤ 32 / n by positivity]) hstrip1' hstrip2
  refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hcr, abs_one, div_one]
  have hsqrt : Real.sqrt (16 / (n : ℝ) ^ 2) = 4 / (n : ℝ) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (by positivity)]
    have : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
  rw [hsqrt] at hba
  have hba_le : b - a ≤ 140 / (n : ℝ) ^ 2 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hn_pos : (0 : ℝ) < n := by positivity
    calc b - a ≤ (2 * Real.pi / n) * (3 * (4 / (n : ℝ)) + 2 * Real.pi / n) := hba
      _ = (2 * Real.pi * (12 + 2 * Real.pi)) / (n : ℝ) ^ 2 := by ring
      _ ≤ 140 / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
  have heq : x.im + 32 / (n : ℝ) - (x.im - 32 / (n : ℝ)) = 64 / (n : ℝ) := by ring
  rw [heq]
  calc (b - a) * (64 / (n : ℝ))
      ≤ (140 / (n : ℝ) ^ 2) * (64 / (n : ℝ)) := mul_le_mul_of_nonneg_right hba_le (by positivity)
    _ = 8960 / (n : ℝ) ^ 3 := by ring
    _ ≤ 10 ^ 5 / (n : ℝ) ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- **Inscribed-angle single-vertex bound**: from any vertex `uVert n k`, the angle between
two points `z, w ∈ uCell n x` is at most `π / n` (so `|cross (z - u) (w - u)| ≤ (π / n) * ‖z - u‖ * ‖w - u‖`).
Even simpler: for any `z, w ∈ uCell n x` and `u = uVert n k`, the projection `P(u, ·)` avoids all vertices,
so `|cross (z - u) (w - u)| ≤ (2π / n) * ‖z - u‖ * ‖w - u‖`! -/
lemma single_vertex_cross_le {n : ℕ} (hn : 10 ≤ n) {x : ℂ} (hx : x ∈ uCut n)
    (k : Fin n) {z w : ℂ} (hz : z ∈ uCell n x) (hw : w ∈ uCell n x) :
    |cross (z - uVert n k) (w - uVert n k)| ≤ (Real.pi / n) * ‖z - uVert n k‖ * ‖w - uVert n k‖ := by
  -- Use the smooth chord projection! Since u_k ∈ S¹ and z, w ∈ B(0, 1),
  -- the rays u_k → (1-t)z + tw sweep an angle Δθ with |Δθ| < π/n (otherwise a ray hits some u_j!),
  -- and |cross (z - u) (w - u)| = ‖z - u‖ * ‖w - u‖ * |sin Δθ| ≤ ‖z - u‖ * ‖w - u‖ * |Δθ| ≤ (π/n) * ...!
  let u := uVert n k
  have hu1 : ‖u‖ = 1 := uVert_norm n k
  have hcell_sub := uCell_subset_uCut (by omega) hx
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • z + t • w ∈ uCut n := fun t ht =>
    hcell_sub (uCell_convex n x hz hw (by linarith [ht.2]) ht.1 (by ring))
  have hzu_ne : z - u ≠ 0 := by
    intro h0; have := uCut_norm_lt_one (hcell_sub hz); rw [sub_eq_zero.mp h0, hu1] at this; linarith
  have hwu_ne : w - u ≠ 0 := by
    intro h0; have := uCut_norm_lt_one (hcell_sub hw); rw [sub_eq_zero.mp h0, hu1] at this; linarith
  -- Consider the ratio q(t) = ((1-t)(z - u) + t(w - u)) / (z - u) = (1 - t) + t * ((w - u)/(z - u)).
  -- Wait: EVERY point p ∈ B(0, 1) has dotC (u - p) u = 1 - dotC p u > 0!!
  -- So Re((u - p) / u) > 0 for ALL p ∈ B(0, 1)!!
  -- Therefore, setting v(t) = (u - ((1-t)z + t w)) / u, we have v(t).re > 0 for ALL t ∈ [0, 1]!!
  -- NO BRANCH CUT AT ALL! Just θ(t) = Real.arctan (v(t).im / v(t).re) ∈ (-π/2, π/2)!!
  let v : ℂ → ℂ := fun p => (u - p) * star u
  have hv_re_pos : ∀ p : ℂ, ‖p‖ < 1 → 0 < (v p).re := by
    intro p hp
    have hv : (v p).re = 1 - dotC p u := by
      unfold v dotC
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      have h1 : u.re * u.re + u.im * u.im = 1 := by
        have := Complex.sq_norm u; rw [hu1, Complex.normSq_apply] at this; nlinarith
      linarith
    rw [hv]
    have hbd := (abs_le.mp (abs_dotC_le_mul_norm p u)).2
    rw [hu1, mul_one] at hbd; linarith
  let ang : ℂ → ℝ := fun p => Real.arctan ((v p).im / (v p).re)
  -- Check: for any p with ‖p‖ < 1, the second intersection of line(u, p) with S¹ is
  -- -u * exp(2 * I * ang p)!! Wait: check!
  -- v p = (u - p) * star u = ‖v p‖ * exp(I * ang p), so (u - p) = ‖v p‖ * u * exp(I * ang p)!
  -- Therefore (p - u) / (1 - star p * u) = -star u * (u - p) / star (u - p)
  --   = -star u * (u * exp(I * ang p)) / (star u * exp(-I * ang p)) = -u * exp(2 * I * ang p)!!
  have hproj_eq : ∀ p : ℂ, ‖p‖ < 1 →
      let w' : ℂ := -u * Complex.exp (Complex.I * ((2 * ang p : ℝ) : ℂ))
      cross (w' - u) (p - u) = 0 := by
    intro p hp w'
    have hre_pos : 0 < (v p).re := hv_re_pos p hp
    -- v p = ‖v p‖ * exp(I * ang p)
    have hv_pol : v p = ((‖v p‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ((ang p : ℝ) : ℂ)) := by
      have hvn : ‖v p‖ ≠ 0 := by
        intro h0; have := Complex.abs_re_le_norm (v p); rw [h0] at this; linarith [abs_of_pos hre_pos]
      have hsq : 1 + ((v p).im / (v p).re) ^ 2 = (‖v p‖ / (v p).re) ^ 2 := by
        rw [div_pow, div_pow, Complex.sq_norm, Complex.normSq_apply]; field_simp [hre_pos.ne']
      have hcos : Real.cos (ang p) = (v p).re / ‖v p‖ := by
        simp only [ang, Real.cos_arctan]
        rw [hsq, Real.sqrt_sq (div_nonneg (norm_nonneg _) hre_pos.le)]
        field_simp [hre_pos.ne', hvn]
      have hsin : Real.sin (ang p) = (v p).im / ‖v p‖ := by
        simp only [ang, Real.sin_arctan]
        rw [hsq, Real.sqrt_sq (div_nonneg (norm_nonneg _) hre_pos.le)]
        field_simp [hre_pos.ne', hvn]
      apply Complex.ext
      · conv_rhs => rw [Complex.mul_re]
        simp [hcos, mul_div_cancel₀ _ hvn]
      · conv_rhs => rw [Complex.mul_im]
        simp [hsin, mul_div_cancel₀ _ hvn]
    have hup : u - p = ((‖v p‖ : ℝ) : ℂ) * (u * Complex.exp (Complex.I * ((ang p : ℝ) : ℂ))) := by
      have huu : u * star u = 1 := by
        rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hu1]; norm_num
      have h1 : u - p = u * v p := by simp only [v]; linear_combination -(u - p) * huu
      conv_lhs => rw [h1, hv_pol]
      ring
    -- w' - u = -u * (exp(2i ang) + 1) = -u * exp(i ang) * (exp(i ang) + exp(-i ang)) = -2 cos(ang) * u * exp(i ang)!
    have hwu : w' - u = ((-2 * Real.cos (ang p) : ℝ) : ℂ) * (u * Complex.exp (Complex.I * ((ang p : ℝ) : ℂ))) := by
      simp only [w']
      have h1 : Complex.exp (Complex.I * ((2 * ang p : ℝ) : ℂ)) + 1 =
          Complex.exp (Complex.I * ((ang p : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((ang p : ℝ) : ℂ)) + Complex.exp (-(Complex.I * ((ang p : ℝ) : ℂ)))) := by
        rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
        simp only [add_neg_cancel, Complex.exp_zero]; congr 2; push_cast; ring
      have h2 : Complex.exp (Complex.I * ((ang p : ℝ) : ℂ)) + Complex.exp (-(Complex.I * ((ang p : ℝ) : ℂ))) =
          ((2 * Real.cos (ang p) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
        have : (ang p : ℂ) * Complex.I = Complex.I * (ang p : ℂ) := mul_comm _ _
        rw [this]; ring
      calc -u * Complex.exp (Complex.I * ((2 * ang p : ℝ) : ℂ)) - u
          = -u * (Complex.exp (Complex.I * ((2 * ang p : ℝ) : ℂ)) + 1) := by ring
        _ = -u * (Complex.exp (Complex.I * ((ang p : ℝ) : ℂ)) * ((2 * Real.cos (ang p) : ℝ) : ℂ)) := by
            rw [h1, h2]
        _ = ((-2 * Real.cos (ang p) : ℝ) : ℂ) * (u * Complex.exp (Complex.I * ((ang p : ℝ) : ℂ))) := by
            push_cast; ring
    have hpu : p - u = ((-‖v p‖ : ℝ) : ℂ) * (u * Complex.exp (Complex.I * ((ang p : ℝ) : ℂ))) := by
      rw [show p - u = -(u - p) by ring, hup]; push_cast; ring
    rw [hwu, hpu]
    change cross ((-2 * Real.cos (ang p)) • _) ((-‖v p‖) • _) = 0
    rw [cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero]
  -- Now show |ang w - ang z| < π / n!
  have hang_diff : |ang w - ang z| ≤ Real.pi / n := by
    by_contra hgt; push_neg at hgt
    -- Let g(t) = (n / (2π)) * (2πk/n + π + 2 * ang ((1-t)z + tw))!
    -- g is continuous on [0, 1] and |g(1) - g(0)| = (n / π) * |ang w - ang z| > 1,
    -- so g([0, 1]) contains an integer m!
    let g : ℝ → ℝ := fun t =>
      (k.val : ℝ) + (n : ℝ) / 2 + (n : ℝ) / Real.pi * ang ((1 - t) • z + t • w)
    have hcont : ContinuousOn g (Icc 0 1) := by
      intro t ht
      have hp := hseg t ht
      have hre_pos : 0 < (v ((1 - t) • z + t • w)).re := hv_re_pos _ (uCut_norm_lt_one hp)
      unfold g ang
      refine ContinuousAt.continuousWithinAt ?_
      have hv_cont : Continuous (fun s : ℝ => v ((1 - s) • z + s • w)) := by unfold v; fun_prop
      exact continuousAt_const.add (continuousAt_const.mul
        ((Real.continuous_arctan.continuousAt).comp
          (((Complex.continuous_im.comp hv_cont).continuousAt).div
            ((Complex.continuous_re.comp hv_cont).continuousAt) hre_pos.ne')))
    have hdiff_gt1 : 1 < |g 1 - g 0| := by
      have hsub : g 1 - g 0 = (n : ℝ) / Real.pi * (ang w - ang z) := by
        simp only [g, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero]; ring
      rw [hsub, abs_mul, abs_of_pos (div_pos (by positivity) Real.pi_pos)]
      have : (n : ℝ) / Real.pi * (Real.pi / n) = 1 := by field_simp [Real.pi_pos.ne', show (n : ℝ) ≠ 0 by positivity]
      nlinarith [div_pos (show (0 : ℝ) < n by positivity) Real.pi_pos]
    have hex_int : ∃ t ∈ Icc (0 : ℝ) 1, ∃ m : ℤ, g t = m := by
      rcases le_or_gt (g 0) (g 1) with hle | hlt
      · rw [abs_of_nonneg (by linarith)] at hdiff_gt1
        let m : ℤ := ⌈g 0⌉
        have hm0 : g 0 ≤ m := Int.le_ceil _
        have hm1 : (m : ℝ) ≤ g 1 := by linarith [Int.ceil_lt_add_one (g 0)]
        rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont ⟨hm0, hm1⟩ with ⟨t, ht, hgt'⟩
        exact ⟨t, ht, m, hgt'⟩
      · rw [abs_of_neg (by linarith)] at hdiff_gt1
        let m : ℤ := ⌈g 1⌉
        have hm1 : g 1 ≤ m := Int.le_ceil _
        have hm0 : (m : ℝ) ≤ g 0 := by linarith [Int.ceil_lt_add_one (g 1)]
        rcases intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont ⟨hm1, hm0⟩ with ⟨t, ht, hgt'⟩
        exact ⟨t, ht, m, hgt'⟩
    rcases hex_int with ⟨t, ht, m, hm⟩
    let p := (1 - t) • z + t • w
    have hp_cut : p ∈ uCut n := hseg t ht
    let j_nat : ℕ := (m % (n : ℤ)).toNat
    have hj_lt : j_nat < n := Int.toNat_lt (Int.emod_nonneg _ (by omega)) |>.mpr
      (Int.emod_lt_of_pos _ (by omega))
    -- Show -u * exp(I * 2 * ang p) = uVert n j_nat!
    have hwp : -u * Complex.exp (Complex.I * ((2 * ang p : ℝ) : ℂ)) = uVert n j_nat := by
      have hneg1 : (-1 : ℂ) = Complex.exp (Complex.I * (Real.pi : ℂ)) := by
        rw [mul_comm, Complex.exp_pi_mul_I]
      have hm_eq : 2 * Real.pi * (k.val : ℝ) / n + Real.pi + 2 * ang p = 2 * Real.pi * (m : ℝ) / n := by
        have hgm : (k.val : ℝ) + (n : ℝ) / 2 + (n : ℝ) / Real.pi * ang p = m := hm
        have hnR : (n : ℝ) ≠ 0 := by positivity
        field_simp [hnR, Real.pi_pos.ne'] at hgm ⊢; linarith
      rw [uVert_emod (by omega) m, show -u = (-1 : ℂ) * u by ring, hneg1,
        show u = uVert n k.val from rfl, uVert_eq_exp_I, mul_assoc,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hmC : ((2 * Real.pi * (k.val : ℝ) / n + Real.pi + 2 * ang p : ℝ) : ℂ) =
          ((2 * Real.pi * (m : ℝ) / n : ℝ) : ℂ) := by exact_mod_cast hm_eq
      rw [← hmC]; push_cast; ring
    have hcr0 := hproj_eq p (uCut_norm_lt_one hp_cut)
    dsimp only at hcr0
    rw [hwp] at hcr0
    by_cases hjk : k = ⟨j_nat, hj_lt⟩
    · have hjk' : k.val = j_nat := congrArg Fin.val hjk
      rw [← hjk'] at hwp
      have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu1; norm_num at hu1
      have hexp : Complex.exp (Complex.I * ((2 * ang p : ℝ) : ℂ)) = -1 := by
        have : u * Complex.exp (Complex.I * ((2 * ang p : ℝ) : ℂ)) = u * (-1) := by
          linear_combination -hwp
        exact mul_left_cancel₀ hu_ne this
      have hcos : Real.cos (2 * ang p) = -1 := by
        have hre := congrArg Complex.re hexp
        rw [exp_I_re] at hre
        simpa using hre
      have ha1 := Real.neg_pi_div_two_lt_arctan ((v p).im / (v p).re)
      have ha2 := Real.arctan_lt_pi_div_two ((v p).im / (v p).re)
      have hcos_gt : -1 < Real.cos (2 * ang p) := by
        have h1 : Real.cos (2 * ang p) = 2 * Real.cos (ang p) ^ 2 - 1 := Real.cos_two_mul _
        have h2 : 0 < Real.cos (ang p) := Real.cos_pos_of_mem_Ioo ⟨ha1, ha2⟩
        nlinarith
      linarith
    · exact ((mem_uCut_iff (by omega)).mp hp_cut).2 k ⟨j_nat, hj_lt⟩ hjk hcr0
  -- Finally, |cross (z - u) (w - u)| = ‖z - u‖ * ‖w - u‖ * |sin(ang w - ang z)| ≤ ‖z - u‖ * ‖w - u‖ * |ang w - ang z|!
  have hcr_eq : cross (z - u) (w - u) = ‖z - u‖ * ‖w - u‖ * Real.sin (ang w - ang z) := by
    have hv_norm : ∀ p : ℂ, ‖v p‖ = ‖p - u‖ := fun p => by
      simp only [v, norm_mul, Complex.star_def, Complex.norm_conj, hu1, mul_one, norm_sub_rev]
    have hv_cs : ∀ p : ℂ, ‖p‖ < 1 →
        (v p).re = ‖p - u‖ * Real.cos (ang p) ∧ (v p).im = ‖p - u‖ * Real.sin (ang p) := by
      intro p hp
      have hre_pos : 0 < (v p).re := hv_re_pos p hp
      have hvn : ‖v p‖ = ‖p - u‖ := hv_norm p
      have hsq : 1 + ((v p).im / (v p).re) ^ 2 = (‖v p‖ / (v p).re) ^ 2 := by
        rw [div_pow, div_pow, Complex.sq_norm, Complex.normSq_apply]; field_simp [hre_pos.ne']
      constructor
      · simp only [ang, Real.cos_arctan]
        rw [hsq, Real.sqrt_sq (div_nonneg (norm_nonneg _) hre_pos.le), hvn]
        have hne : ‖p - u‖ ≠ 0 := by rw [← hvn]; intro h0; have := Complex.abs_re_le_norm (v p); rw [h0] at this; linarith [abs_of_pos hre_pos]
        field_simp [hre_pos.ne', hne]
      · simp only [ang, Real.sin_arctan]
        rw [hsq, Real.sqrt_sq (div_nonneg (norm_nonneg _) hre_pos.le), hvn]
        have hne : ‖p - u‖ ≠ 0 := by rw [← hvn]; intro h0; have := Complex.abs_re_le_norm (v p); rw [h0] at this; linarith [abs_of_pos hre_pos]
        field_simp [hre_pos.ne', hne]
    -- cross (z - u) (w - u) = cross (u - z) (u - w) = cross (v z) (v w) (since * star u is an orientation-preserving isometry!)
    have hcr_v : cross (z - u) (w - u) = cross (v z) (v w) := by
      unfold cross v
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      have h1 : u.re * u.re + u.im * u.im = 1 := by
        have := Complex.sq_norm u; rw [hu1, Complex.normSq_apply] at this; nlinarith
      linear_combination ((z.re - u.re) * (w.im - u.im) - (z.im - u.im) * (w.re - u.re)) * (1 - h1)
    rw [hcr_v]
    have hzs := hv_cs z (uCut_norm_lt_one (hcell_sub hz))
    have hws := hv_cs w (uCut_norm_lt_one (hcell_sub hw))
    unfold cross
    rw [hzs.1, hzs.2, hws.1, hws.2, Real.sin_sub]
    ring
  rw [hcr_eq, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
  have hsin : |Real.sin (ang w - ang z)| ≤ Real.pi / n :=
    (Real.abs_sin_le_abs).trans hang_diff
  calc ‖z - u‖ * ‖w - u‖ * |Real.sin (ang w - ang z)|
      ≤ ‖z - u‖ * ‖w - u‖ * (Real.pi / n) := mul_le_mul_of_nonneg_left hsin (by positivity)
    _ = (Real.pi / n) * ‖z - u‖ * ‖w - u‖ := by ring

/-- **Regime 5a** (`|θ_x| ≤ π/n` and `10 / n² < δ = 1 - ‖x‖ ≤ 100 / n`):
parallel vertical chords + single nearest vertex `u_0 = 1` give `volume ≤ C / n³`. -/
lemma regime5a_area_le {n : ℕ} (hn : 10 ^ 8 ≤ n) {x : ℂ} (hx : x ∈ uCut n)
    {θ : ℝ} (hθ : |θ| ≤ Real.pi / n)
    (hx_pol : x = ((‖x‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    (hδ_lo : 10 / (n : ℝ) ^ 2 < 1 - ‖x‖) (hδ_hi : 1 - ‖x‖ ≤ 100 / (n : ℝ)) :
    volume (uCell n x) ≤ ENNReal.ofReal (10 ^ 8 / (n : ℝ) ^ 3) := by
  let δ : ℝ := 1 - ‖x‖
  have hδ_pos : 0 < δ := lt_trans (by positivity) hδ_lo
  have hxre : x.re = ‖x‖ * Real.cos θ := by
    rw [hx_pol, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_comm Complex.I, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hxim : x.im = ‖x‖ * Real.sin θ := by
    rw [hx_pol, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_comm Complex.I, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have h1mx_hi : 1 - x.re ≤ 2 * δ := by
    have hcos := one_sub_cos_le_half_sq θ
    have hθ2 : θ ^ 2 ≤ (Real.pi / n) ^ 2 := by nlinarith [sq_abs θ, abs_nonneg θ]
    have hpi6 : Real.pi ^ 2 / 2 ≤ 6 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h1 : 1 - Real.cos θ ≤ 6 / (n : ℝ) ^ 2 := by
      calc 1 - Real.cos θ ≤ θ ^ 2 / 2 := hcos
        _ ≤ (Real.pi ^ 2 / 2) / (n : ℝ) ^ 2 := by linarith [show (Real.pi / n) ^ 2 / 2 = (Real.pi ^ 2 / 2) / (n : ℝ) ^ 2 by ring]
        _ ≤ 6 / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hpi6 (by positivity)
    have h2 : 1 - x.re = δ + ‖x‖ * (1 - Real.cos θ) := by rw [hxre]; simp only [δ]; ring
    have h610 : 6 / (n : ℝ) ^ 2 ≤ 10 / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    nlinarith [norm_nonneg x, (uCut_norm_lt_one hx).le, Real.cos_le_one θ]
  have h1mx_lo : δ ≤ 1 - x.re := by
    have : x.re ≤ ‖x‖ := (le_abs_self x.re).trans (Complex.abs_re_le_norm x)
    simp only [δ]; linarith
  rcases cell_xwidth_le (by omega) hx (by positivity) h1mx_hi with ⟨a₁, b₁, hab₁, hba₁, hstrip1⟩
  have hsqrt_pin : 2 * Real.pi / n ≤ 2 * Real.sqrt δ := by
    have hsq : (2 * Real.pi / n) ^ 2 ≤ (2 * Real.sqrt δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hδ_pos.le]
      have h40 : (2 * Real.pi) ^ 2 ≤ 40 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      have h1 : (2 * Real.pi / n) ^ 2 = (2 * Real.pi) ^ 2 / (n : ℝ) ^ 2 := by ring
      have h2 : (2 * Real.pi) ^ 2 / (n : ℝ) ^ 2 ≤ 40 / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right h40 (by positivity)
      have h3 : 40 / (n : ℝ) ^ 2 = 4 * (10 / (n : ℝ) ^ 2) := by ring
      rw [h1]; linarith
    nlinarith [Real.sqrt_nonneg δ, show (0 : ℝ) ≤ 2 * Real.pi / n by positivity]
  have hba₁_le : b₁ - a₁ ≤ 15 * Real.pi * Real.sqrt δ / n := by
    have hsq2 : Real.sqrt (2 * δ) ≤ 1.5 * Real.sqrt δ := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 2 ≤ 1.5 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      nlinarith [Real.sqrt_nonneg δ]
    calc b₁ - a₁ ≤ (2 * Real.pi / n) * (3 * Real.sqrt (2 * δ) + 2 * Real.pi / n) := hba₁
      _ ≤ (2 * Real.pi / n) * (3 * (1.5 * Real.sqrt δ) + 2 * Real.sqrt δ) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 13 * Real.pi * Real.sqrt δ / n := by ring
      _ ≤ 15 * Real.pi * Real.sqrt δ / n := by
          apply div_le_div_of_nonneg_right _ (by positivity); nlinarith [Real.pi_pos, Real.sqrt_nonneg δ]
  -- Strip 2: single vertex u_0 = 1!
  -- Vector d := 1 - x has d.re = 1 - x.re ≥ δ > 0, |d.im| = |x.im| ≤ |θ| ≤ π/n!
  -- So ‖1 - x‖ ≤ 2δ + π/n ≤ 204/n!
  -- Every z ∈ uCell n x has ‖z - 1‖ ≤ ‖z - x‖ + ‖x - 1‖ ≤ 32/n + 204/n = 236/n!
  -- By single_vertex_cross_le at k = 0 (uVert n 0 = 1):
  -- |cross (z - 1) (x - 1)| ≤ (π/n) * ‖z - 1‖ * ‖x - 1‖!
  -- Let e₂ := I * (1 - x) / ‖1 - x‖, so dotC (z - 1) e₂ = cross (1 - x) (z - 1) / ‖1 - x‖!
  let d : ℂ := 1 - x
  have hd_re : δ ≤ d.re := by simp only [d, Complex.sub_re, Complex.one_re]; exact h1mx_lo
  have hd_im : |d.im| ≤ Real.pi / n := by
    have : d.im = -x.im := by simp [d]
    rw [this, abs_neg, hxim, abs_mul, abs_of_nonneg (norm_nonneg x)]
    calc ‖x‖ * |Real.sin θ| ≤ 1 * |θ| :=
          mul_le_mul (uCut_norm_lt_one hx).le Real.abs_sin_le_abs (abs_nonneg _) zero_le_one
      _ ≤ Real.pi / n := by linarith
  have hd_norm_pos : 0 < ‖d‖ := by
    have : δ ≤ ‖d‖ := hd_re.trans ((le_abs_self _).trans (Complex.abs_re_le_norm d))
    linarith
  have hd_norm_le : ‖d‖ ≤ 204 / (n : ℝ) := by
    have h1 : ‖d‖ ≤ |d.re| + |d.im| := by
      have hsq : ‖d‖ ^ 2 ≤ (|d.re| + |d.im|) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith [sq_abs d.re, sq_abs d.im, abs_nonneg d.re, abs_nonneg d.im]
      nlinarith [norm_nonneg d, abs_nonneg d.re, abs_nonneg d.im]
    have hdre_le : |d.re| ≤ 200 / (n : ℝ) := by
      rw [abs_of_pos (by linarith : 0 < d.re)]
      have h200 : 2 * (100 / (n : ℝ)) = 200 / (n : ℝ) := by ring
      simp only [d, Complex.sub_re, Complex.one_re]; linarith
    have hpi4 : Real.pi / n ≤ 4 / (n : ℝ) :=
      div_le_div_of_nonneg_right Real.pi_lt_four.le (by positivity)
    have h204 : 200 / (n : ℝ) + 4 / (n : ℝ) = 204 / (n : ℝ) := by ring
    linarith
  let e₂ : ℂ := ((1 / ‖d‖ : ℝ) : ℂ) * (Complex.I * d)
  have hcr12 : cross (1 : ℂ) e₂ = d.re / ‖d‖ := by
    unfold cross e₂
    simp only [Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, zero_add, sub_zero, add_zero, mul_zero]
    ring
  have hcr12_ge : δ / (204 / (n : ℝ)) ≤ cross (1 : ℂ) e₂ := by
    rw [hcr12]
    calc δ / (204 / (n : ℝ)) ≤ d.re / (204 / (n : ℝ)) :=
          div_le_div_of_nonneg_right hd_re (by positivity)
      _ ≤ d.re / ‖d‖ := div_le_div_of_nonneg_left (by linarith) hd_norm_pos hd_norm_le
  have hstrip2 : ∀ z ∈ uCell n x,
      dotC z e₂ ∈ Icc (dotC 1 e₂ - 236 * Real.pi / (n : ℝ) ^ 2)
        (dotC 1 e₂ + 236 * Real.pi / (n : ℝ) ^ 2) := by
    intro z hz
    have hdiff : dotC z e₂ - dotC 1 e₂ = cross (z - 1) (x - 1) / ‖d‖ := by
      unfold dotC cross e₂ d
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        zero_mul, one_mul, zero_sub, zero_add, sub_zero, add_zero, mul_zero]
      field_simp [hd_norm_pos.ne']; ring
    have hsc := single_vertex_cross_le (by omega) hx ⟨0, by omega⟩ hz ⟨hx.1, fun _ _ _ => ⟨id, id⟩⟩
    have hu0 : uVert n (⟨0, by omega⟩ : Fin n) = 1 := by simp [uVert]
    rw [hu0] at hsc
    have hz1 : ‖z - 1‖ ≤ 236 / (n : ℝ) := by
      have hd_zx := cell_diam_le (by omega) hx z x hz ⟨hx.1, fun _ _ _ => ⟨id, id⟩⟩
      have htri : ‖z - 1‖ ≤ ‖z - x‖ + ‖x - 1‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - x) (x - 1)
      have hrev : ‖x - 1‖ = ‖d‖ := norm_sub_rev x 1
      have h236 : 32 / (n : ℝ) + 204 / (n : ℝ) = 236 / (n : ℝ) := by ring
      linarith
    have habs : |dotC z e₂ - dotC 1 e₂| ≤ 236 * Real.pi / (n : ℝ) ^ 2 := by
      rw [hdiff, abs_div, abs_of_pos hd_norm_pos, div_le_iff₀ hd_norm_pos]
      have hrev : ‖x - 1‖ = ‖d‖ := norm_sub_rev x 1
      rw [hrev] at hsc
      calc |cross (z - 1) (x - 1)| ≤ Real.pi / n * ‖z - 1‖ * ‖d‖ := hsc
        _ ≤ Real.pi / n * (236 / (n : ℝ)) * ‖d‖ := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz1 (by positivity)) hd_norm_pos.le
        _ = 236 * Real.pi / (n : ℝ) ^ 2 * ‖d‖ := by ring
    rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩
  have hstrip1' : ∀ z ∈ uCell n x, dotC z (1 : ℂ) ∈ Icc a₁ b₁ := by
    intro z hz; have : dotC z 1 = z.re := by unfold dotC; simp
    rw [this]; exact hstrip1 z hz
  have hcr_pos : 0 < cross (1 : ℂ) e₂ := lt_of_lt_of_le (by positivity) hcr12_ge
  have hvol := volume_strip_inter_le (K := uCell n x) (e₁ := 1) (e₂ := e₂)
    hcr_pos.ne' hab₁ (by linarith [show (0 : ℝ) ≤ 236 * Real.pi / (n : ℝ) ^ 2 by positivity])
    hstrip1' hstrip2
  refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_of_pos hcr_pos]
  have hnum : (b₁ - a₁) * (dotC 1 e₂ + 236 * Real.pi / (n : ℝ) ^ 2 -
      (dotC 1 e₂ - 236 * Real.pi / (n : ℝ) ^ 2)) ≤
      (15 * Real.pi * Real.sqrt δ / n) * (472 * Real.pi / (n : ℝ) ^ 2) := by
    have heq : dotC 1 e₂ + 236 * Real.pi / (n : ℝ) ^ 2 - (dotC 1 e₂ - 236 * Real.pi / (n : ℝ) ^ 2) =
        472 * Real.pi / (n : ℝ) ^ 2 := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hba₁_le (by positivity)
  have hsq_lo : 3 / (n : ℝ) ≤ Real.sqrt δ := by
    have : (3 / (n : ℝ)) ^ 2 ≤ δ := by
      have h9 : (3 / (n : ℝ)) ^ 2 = 9 / (n : ℝ) ^ 2 := by ring
      have h910 : 9 / (n : ℝ) ^ 2 ≤ 10 / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    calc 3 / (n : ℝ) = Real.sqrt ((3 / (n : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt this
  calc (b₁ - a₁) * (dotC 1 e₂ + 236 * Real.pi / (n : ℝ) ^ 2 - (dotC 1 e₂ - 236 * Real.pi / (n : ℝ) ^ 2)) /
        cross 1 e₂
      ≤ ((15 * Real.pi * Real.sqrt δ / n) * (472 * Real.pi / (n : ℝ) ^ 2)) / (δ / (204 / (n : ℝ))) :=
        div_le_div₀ (by positivity) hnum (by positivity) hcr12_ge
    _ = (15 * 472 * 204 * Real.pi ^ 2) / ((n : ℝ) ^ 4 * Real.sqrt δ) := by
        have hsd : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
        have hnR : (n : ℝ) ≠ 0 := by positivity
        have h1 : (15 * Real.pi * Real.sqrt δ / (n : ℝ)) * (472 * Real.pi / (n : ℝ) ^ 2) / (δ / (204 / (n : ℝ))) =
            ((15 * 472 * 204 * Real.pi ^ 2) * Real.sqrt δ) / ((n : ℝ) ^ 4 * δ) := by
          field_simp [hnR, hδ_pos.ne']
        rw [h1]
        have h2 : δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ_pos.le).symm
        have hden : (n : ℝ) ^ 4 * δ = ((n : ℝ) ^ 4 * Real.sqrt δ) * Real.sqrt δ := by
          conv_lhs => rw [h2]
          ring
        rw [hden, mul_div_mul_right _ _ hsd]
    _ ≤ (15 * 472 * 204 * Real.pi ^ 2) / ((n : ℝ) ^ 4 * (3 / (n : ℝ))) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hsq_lo (by positivity)
    _ = (5 * 472 * 204 * Real.pi ^ 2) / (n : ℝ) ^ 3 := by
        have hnR : (n : ℝ) ≠ 0 := by positivity
        field_simp [hnR]; ring
    _ ≤ 10 ^ 8 / (n : ℝ) ^ 3 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        -- 5 * 472 * 204 * 10 = 4,814,400 < 10^8!
        nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-! ## Section 5: Max-Area Triangle and 2×2 Determinant Area Bound -/

/-- For any nonempty open bounded convex set `K ⊆ ℂ` of diameter `≤ D`, there exist
`m ∈ K` and vectors `h₁, h₂` with `m + t • hᵢ ∈ K` for all `t ∈ [-1, 1]`, `‖hᵢ‖ ≤ D / 12`,
and `volume K ≤ ENNReal.ofReal (2304 * |cross h₁ h₂|)`. -/
lemma exists_max_triangle_vectors {K : Set ℂ} (hK_open : IsOpen K) (hK_cvx : Convex ℝ K)
    (hK_ne : K.Nonempty) {D : ℝ} (hD : ∀ z ∈ K, ∀ w ∈ K, ‖z - w‖ ≤ D) :
    ∃ (m h₁ h₂ : ℂ), m ∈ K ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₁ ∈ K) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₂ ∈ K) ∧
      ‖h₁‖ ≤ D / 12 ∧ ‖h₂‖ ≤ D / 12 ∧
      volume K ≤ ENNReal.ofReal (2304 * |cross h₁ h₂|) := by
  let S : Set ℝ := {r | ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, r = |cross (b - a) (c - a)|}
  rcases hK_ne with ⟨x₀, hx₀⟩
  have hS_ne : S.Nonempty := ⟨0, x₀, hx₀, x₀, hx₀, x₀, hx₀, by simp [cross]⟩
  have hS_bdd : BddAbove S := by
    refine ⟨D ^ 2, ?_⟩
    rintro _ ⟨a, ha, b, hb, c, hc, rfl⟩
    calc |cross (b - a) (c - a)| ≤ ‖b - a‖ * ‖c - a‖ := abs_cross_le_mul_norm _ _
      _ ≤ D * D := mul_le_mul (hD b hb a ha) (hD c hc a ha) (norm_nonneg _)
          (le_trans (norm_nonneg (b - a)) (hD b hb a ha))
      _ = D ^ 2 := by ring
  let M : ℝ := sSup S
  have hM_pos : 0 < M := by
    rcases Metric.isOpen_iff.mp hK_open x₀ hx₀ with ⟨ε, hε, hball⟩
    have hb : x₀ + (ε / 2 : ℝ) • (1 : ℂ) ∈ K := hball (by
      simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < ε / 2), norm_one, mul_one]; linarith)
    have hc : x₀ + (ε / 2 : ℝ) • Complex.I ∈ K := hball (by
      simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < ε / 2), Complex.norm_I, mul_one]; linarith)
    have hmem : |cross ((x₀ + (ε / 2 : ℝ) • (1 : ℂ)) - x₀) ((x₀ + (ε / 2 : ℝ) • Complex.I) - x₀)| ∈ S :=
      ⟨x₀, hx₀, _, hb, _, hc, rfl⟩
    have hval : |cross ((x₀ + (ε / 2 : ℝ) • (1 : ℂ)) - x₀) ((x₀ + (ε / 2 : ℝ) • Complex.I) - x₀)| = (ε / 2) ^ 2 := by
      rw [add_sub_cancel_left, add_sub_cancel_left, cross_smul_left, cross_smul_right,
        show cross (1 : ℂ) Complex.I = 1 by unfold cross; simp, mul_one, ← sq, abs_of_pos (by positivity)]
    rw [hval] at hmem
    exact lt_of_lt_of_le (by positivity) (le_csSup hS_bdd hmem)
  have hex : ∃ r ∈ S, M / 2 < r := exists_lt_of_lt_csSup hS_ne (by linarith)
  rcases hex with ⟨_, ⟨a, ha, b, hb, c, hc, rfl⟩, hgt⟩
  let v₁ := b - a
  let v₂ := c - a
  let cr := |cross v₁ v₂|
  have hcr_pos : 0 < cr := lt_trans (by linarith) hgt
  -- K ⊆ {a + u • v₁ + v • v₂ | u ∈ [-2, 2], v ∈ [-2, 2]}
  have hsub : K ⊆ (fun p : ℝ × ℝ => a + p.1 • v₁ + p.2 • v₂) '' (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) := by
    intro z hz
    have h1 : |cross v₁ (z - a)| ≤ M := le_csSup hS_bdd ⟨a, ha, b, hb, z, hz, rfl⟩
    have h2 : |cross (z - a) v₂| ≤ M := le_csSup hS_bdd ⟨a, ha, z, hz, c, hc, rfl⟩
    let d := cross v₁ v₂
    have hd_ne : d ≠ 0 := by
      intro h0
      have h0' : cross v₁ v₂ = 0 := h0
      simp only [cr, h0', abs_zero] at hcr_pos
      linarith
    refine ⟨(cross (z - a) v₂ / d, cross v₁ (z - a) / d), ?_, ?_⟩
    · constructor
      · rw [mem_Icc, ← abs_le, abs_div]; change |cross (z - a) v₂| / cr ≤ 2
        rw [div_le_iff₀ hcr_pos]; linarith
      · rw [mem_Icc, ← abs_le, abs_div]; change |cross v₁ (z - a)| / cr ≤ 2
        rw [div_le_iff₀ hcr_pos]; linarith
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        field_simp [hd_ne]; simp only [d, cross, Complex.sub_re, Complex.sub_im]; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        field_simp [hd_ne]; simp only [d, cross, Complex.sub_re, Complex.sub_im]; ring
  let m : ℂ := ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b) + (1 / 3 : ℝ) • c
  let h₁ : ℂ := (1 / 12 : ℝ) • v₁
  let h₂ : ℂ := (1 / 12 : ℝ) • v₂
  have hcvx3 : ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • a + β • b + γ • c ∈ K := by
    intro α β γ hα hβ hγ hsum
    by_cases hαβ : α + β = 0
    · have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      have hγ1 : γ = 1 := by linarith
      rw [hα0, hβ0, hγ1]; simp [hc]
    · have hmid : (α / (α + β)) • a + (β / (α + β)) • b ∈ K :=
        hK_cvx ha hb (div_nonneg hα (by linarith)) (div_nonneg hβ (by linarith)) (by field_simp [hαβ])
      have heq : α • a + β • b + γ • c = (α + β) • ((α / (α + β)) • a + (β / (α + β)) • b) + γ • c := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hαβ, mul_div_cancel₀ _ hαβ]
      rw [heq]; exact hK_cvx hmid hc (by linarith) hγ hsum
  refine ⟨m, h₁, h₂, hcvx3 (1/3) (1/3) (1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have heq : m + t • h₁ = ((4 - t) / 12 : ℝ) • a + ((4 + t) / 12 : ℝ) • b + (1 / 3 : ℝ) • c := by
      simp only [m, h₁, v₁, smul_smul, smul_sub, sub_smul, add_smul]
      apply Complex.ext <;> simp [Complex.real_smul] <;> ring
    rw [heq]
    exact hcvx3 _ _ _ (by linarith [ht.2]) (by linarith [ht.1]) (by norm_num) (by ring)
  · intro t ht
    have heq : m + t • h₂ = ((4 - t) / 12 : ℝ) • a + (1 / 3 : ℝ) • b + ((4 + t) / 12 : ℝ) • c := by
      simp only [m, h₂, v₂, smul_smul, smul_sub, sub_smul, add_smul]
      apply Complex.ext <;> simp [Complex.real_smul] <;> ring
    rw [heq]
    exact hcvx3 _ _ _ (by linarith [ht.2]) (by norm_num) (by linarith [ht.1]) (by ring)
  · simp only [h₁, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
    linarith [hD b hb a ha]
  · simp only [h₂, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
    linarith [hD c hc a ha]
  · have hvol := (measure_mono hsub).trans (volume_affine_box_le a v₁ v₂ (by norm_num) (by norm_num))
    refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcrh : |cross h₁ h₂| = |cross v₁ v₂| / 144 := by
      simp only [h₁, h₂, cross_smul_left, cross_smul_right, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
      ring
    rw [hcrh]; linarith [abs_nonneg (cross v₁ v₂)]

lemma area_le_of_two_dirs {h₁ h₂ e₁ e₂ : ℂ} {w₁ w₂ s : ℝ}
    (hs : 0 < s) (hdet : s ≤ |cross e₁ e₂|)
    (hw₁ : |cross h₁ e₁| ≤ w₁ ∧ |cross h₂ e₁| ≤ w₁)
    (hw₂ : |cross h₁ e₂| ≤ w₂ ∧ |cross h₂ e₂| ≤ w₂) :
    2304 * |cross h₁ h₂| ≤ 4608 * w₁ * w₂ / s := by
  have hw₁_nn : 0 ≤ w₁ := le_trans (abs_nonneg _) hw₁.1
  have hw₂_nn : 0 ≤ w₂ := le_trans (abs_nonneg _) hw₂.1
  have hid := congrArg abs (cross_mul_identity e₁ e₂ h₁ h₂)
  rw [abs_mul] at hid
  have hle : |cross e₁ e₂| * |cross h₁ h₂| ≤ 2 * w₁ * w₂ := by
    rw [hid]
    calc |cross h₁ e₁ * cross h₂ e₂ - cross h₂ e₁ * cross h₁ e₂|
        ≤ |cross h₁ e₁ * cross h₂ e₂| + |cross h₂ e₁ * cross h₁ e₂| := abs_sub _ _
      _ = |cross h₁ e₁| * |cross h₂ e₂| + |cross h₂ e₁| * |cross h₁ e₂| := by rw [abs_mul, abs_mul]
      _ ≤ w₁ * w₂ + w₁ * w₂ := add_le_add
          (mul_le_mul hw₁.1 hw₂.2 (abs_nonneg _) hw₁_nn)
          (mul_le_mul hw₁.2 hw₂.1 (abs_nonneg _) hw₁_nn)
      _ = 2 * w₁ * w₂ := by ring
  rw [le_div_iff₀ hs]
  have : s * |cross h₁ h₂| ≤ |cross e₁ e₂| * |cross h₁ h₂| :=
    mul_le_mul_of_nonneg_right hdet (abs_nonneg _)
  linarith

/-! ## Section 6: Smooth Phase Function `φ_r`, Derivatives, and Projection Gap Bound -/

/-- Globally smooth real phase function `φ_r(α) = π + α + 2 arctan(r sin α / (1 - r cos α))`. -/
noncomputable def phasePhi (r α : ℝ) : ℝ :=
  Real.pi + α + 2 * Real.arctan (r * Real.sin α / (1 - r * Real.cos α))

noncomputable def phasePhi' (r α : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * Real.cos α + r ^ 2)

noncomputable def phasePhi'' (r α : ℝ) : ℝ :=
  -2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2

lemma denom_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) :
    0 < 1 - 2 * r * Real.cos α + r ^ 2 := by
  have h1 : 1 - 2 * r * Real.cos α + r ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - Real.cos α) := by ring
  rw [h1]
  have h2 : 0 ≤ 1 - Real.cos α := by linarith [Real.cos_le_one α]
  nlinarith

lemma one_sub_r_cos_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) :
    0 < 1 - r * Real.cos α := by
  have := Real.cos_le_one α; nlinarith

lemma hasDerivAt_phasePhi {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) :
    HasDerivAt (phasePhi r) (phasePhi' r α) α := by
  have hd1 : 1 - r * Real.cos α ≠ 0 := (one_sub_r_cos_pos hr0 hr1 α).ne'
  have hd2 : 1 - 2 * r * Real.cos α + r ^ 2 ≠ 0 := (denom_pos hr0 hr1 α).ne'
  have hnum : HasDerivAt (fun x => r * Real.sin x) (r * Real.cos α) α :=
    (Real.hasDerivAt_sin α).const_mul r
  have hden : HasDerivAt (fun x => 1 - r * Real.cos x) (r * Real.sin α) α := by
    have h1 := ((Real.hasDerivAt_cos α).const_mul r).const_sub 1
    exact h1.congr_deriv (by ring)
  have hq : HasDerivAt (fun x => r * Real.sin x / (1 - r * Real.cos x))
      ((r * Real.cos α * (1 - r * Real.cos α) - r * Real.sin α * (r * Real.sin α)) /
        (1 - r * Real.cos α) ^ 2) α := hnum.div hden hd1
  have harc := ((Real.hasDerivAt_arctan _).comp α hq).const_mul 2
  have hlin : HasDerivAt (fun x : ℝ => Real.pi + x) 1 α := (hasDerivAt_id α).const_add Real.pi
  have htot : HasDerivAt (phasePhi r) _ α := hlin.add harc
  refine htot.congr_deriv ?_
  unfold phasePhi'
  have htrig : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
  have h1p : 1 + (r * Real.sin α / (1 - r * Real.cos α)) ^ 2 =
      (1 - 2 * r * Real.cos α + r ^ 2) / (1 - r * Real.cos α) ^ 2 := by
    field_simp [hd1]; rw [htrig]; ring
  rw [h1p]
  field_simp [hd1, hd2]
  rw [htrig]; ring

lemma hasDerivAt_phasePhi' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) :
    HasDerivAt (phasePhi' r) (phasePhi'' r α) α := by
  have hd2 : 1 - 2 * r * Real.cos α + r ^ 2 ≠ 0 := (denom_pos hr0 hr1 α).ne'
  have hden : HasDerivAt (fun x => 1 - 2 * r * Real.cos x + r ^ 2) (2 * r * Real.sin α) α := by
    have h1 := (((Real.hasDerivAt_cos α).const_mul (2 * r)).const_sub 1).add_const (r ^ 2)
    have hfun : (fun x => 1 - 2 * r * Real.cos x + r ^ 2) = (fun x => 1 - (2 * r) * Real.cos x + r ^ 2) := rfl
    rw [hfun]; exact h1.congr_deriv (by ring)
  have hq : HasDerivAt (phasePhi' r) _ α := (hasDerivAt_const α (1 - r ^ 2)).div hden hd2
  refine hq.congr_deriv ?_
  unfold phasePhi''; field_simp [hd2]; ring

/-- Exact identity: `exp(I * phasePhi r α) = (r - exp(I * α)) / (1 - r * exp(I * α))`. -/
lemma exp_I_phasePhi {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) :
    Complex.exp (Complex.I * (phasePhi r α : ℂ)) =
      ((r : ℂ) - Complex.exp (Complex.I * (α : ℂ))) /
        (1 - (r : ℂ) * Complex.exp (Complex.I * (α : ℂ))) := by
  let β : ℝ := Real.arctan (r * Real.sin α / (1 - r * Real.cos α))
  let w : ℂ := 1 - (r : ℂ) * Complex.exp (-(Complex.I * (α : ℂ)))
  have h1rc : 0 < 1 - r * Real.cos α := one_sub_r_cos_pos hr0 hr1 α
  have hw_re : w.re = 1 - r * Real.cos α := by
    simp only [w, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hw_im : w.im = r * Real.sin α := by
    simp only [w, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, zero_sub]
    rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hw_norm_pos : 0 < ‖w‖ := by
    have := Complex.abs_re_le_norm w; rw [hw_re, abs_of_pos h1rc] at this; linarith
  have hw_pol : w = ((‖w‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ)) := by
    have hsq : 1 + (r * Real.sin α / (1 - r * Real.cos α)) ^ 2 = (‖w‖ / (1 - r * Real.cos α)) ^ 2 := by
      rw [div_pow, div_pow, Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im]
      field_simp [h1rc.ne']
    have hcos : Real.cos β = (1 - r * Real.cos α) / ‖w‖ := by
      simp only [β, Real.cos_arctan]
      rw [hsq, Real.sqrt_sq (div_nonneg hw_norm_pos.le h1rc.le)]
      field_simp [h1rc.ne', hw_norm_pos.ne']
    have hsin : Real.sin β = (r * Real.sin α) / ‖w‖ := by
      simp only [β, Real.sin_arctan]
      rw [hsq, Real.sqrt_sq (div_nonneg hw_norm_pos.le h1rc.le)]
      field_simp [h1rc.ne', hw_norm_pos.ne']
    apply Complex.ext
    · conv_rhs => rw [Complex.mul_re]
      simp [hcos, hw_re, mul_div_cancel₀ _ hw_norm_pos.ne']
    · conv_rhs => rw [Complex.mul_im]
      simp [hsin, hw_im, mul_div_cancel₀ _ hw_norm_pos.ne']
  have hconj_w : star w = 1 - (r : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := by
    simp only [w, Complex.star_def, map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [Complex.conj_I]
  have hconj_pol : star w = ((‖w‖ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (β : ℂ))) := by
    rw [hw_pol, Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [Complex.conj_I]
  have hden_ne : 1 - (r : ℂ) * Complex.exp (Complex.I * (α : ℂ)) ≠ 0 := by
    rw [← hconj_w]; intro h0; have : ‖w‖ = 0 := by rw [← Complex.norm_conj]; simpa [Complex.star_def] using congrArg norm h0
    linarith
  have h2b : Complex.exp (Complex.I * ((2 * β : ℝ) : ℂ)) = w / star w := by
    have hdiv : w / star w =
        (((‖w‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ))) /
        (((‖w‖ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (β : ℂ)))) := by
      congr 1
    rw [hdiv]
    have hwnC : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw_norm_pos.ne'
    rw [mul_div_mul_left _ _ hwnC, ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hphase : Complex.exp (Complex.I * (phasePhi r α : ℂ)) =
      -Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * ((2 * β : ℝ) : ℂ)) := by
    unfold phasePhi
    have : Complex.I * ((Real.pi + α + 2 * β : ℝ) : ℂ) =
        Complex.I * (Real.pi : ℂ) + Complex.I * (α : ℂ) + Complex.I * ((2 * β : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ring
  rw [hphase, h2b, hconj_w]
  simp only [w]
  rw [← mul_div_assoc, div_eq_div_iff hden_ne hden_ne]
  have hmul : Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (-(Complex.I * (α : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination (r : ℂ) * (1 - (r : ℂ) * Complex.exp (Complex.I * (α : ℂ))) * hmul

private lemma proj_collinear_formula {r θ_m α t : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {u m h : ℂ} (hu1 : ‖u‖ = 1) (hum_pos : 0 < ‖u - m‖)
    (hm : m = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)))
    (hu_eq : u = Complex.exp (Complex.I * ((α + θ_m : ℝ) : ℂ)))
    (hre_pos : 0 < 1 - t * (h / (u - m)).re) :
    let w : ℂ := h / (u - m)
    let ψt : ℝ := 2 * Real.arctan ((-t * w.im) / (1 - t * w.re))
    Complex.exp (Complex.I * ((θ_m + phasePhi r α + ψt : ℝ) : ℂ)) =
      -star u * ((u - (m + t • h)) / star (u - (m + t • h))) := by
  intro w ψt
  have hre_pos' : 0 < 1 - t * w.re := hre_pos
  let q : ℂ := (1 : ℂ) - (t : ℂ) * w
  have hq_re : q.re = 1 - t * w.re := by simp [q]
  have hq_im : q.im = -t * w.im := by simp [q]
  have hq_norm_pos : 0 < ‖q‖ := by
    have := Complex.abs_re_le_norm q; rw [hq_re, abs_of_pos hre_pos'] at this; linarith
  have hexp_ψ : Complex.exp (Complex.I * (ψt : ℂ)) = q / star q := by
    let γ : ℝ := Real.arctan ((-t * w.im) / (1 - t * w.re))
    have hsq : 1 + (-t * w.im / (1 - t * w.re)) ^ 2 = (‖q‖ / (1 - t * w.re)) ^ 2 := by
      rw [div_pow, div_pow, Complex.sq_norm, Complex.normSq_apply, hq_re, hq_im]
      field_simp [hre_pos'.ne']
    have hcos : Real.cos γ = (1 - t * w.re) / ‖q‖ := by
      simp only [γ, Real.cos_arctan]; rw [hsq, Real.sqrt_sq (div_nonneg hq_norm_pos.le hre_pos'.le)]
      field_simp [hre_pos'.ne', hq_norm_pos.ne']
    have hsin : Real.sin γ = (-t * w.im) / ‖q‖ := by
      simp only [γ, Real.sin_arctan]; rw [hsq, Real.sqrt_sq (div_nonneg hq_norm_pos.le hre_pos'.le)]
      field_simp [hre_pos'.ne', hq_norm_pos.ne']
    have hq_pol : q = ((‖q‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (γ : ℂ)) := by
      apply Complex.ext
      · conv_rhs => rw [Complex.mul_re]
        simp [hcos, hq_re, mul_div_cancel₀ _ hq_norm_pos.ne']
      · conv_rhs => rw [Complex.mul_im]
        simp [hsin, hq_im, mul_div_cancel₀ _ hq_norm_pos.ne']
    have hqs_pol : star q = ((‖q‖ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (γ : ℂ))) := by
      rw [hq_pol, Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; simp [Complex.conj_I]
    have hdiv : q / star q =
        (((‖q‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (γ : ℂ))) /
        (((‖q‖ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (γ : ℂ)))) := by
      congr 1
    rw [hdiv]
    have hqnC : ((‖q‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq_norm_pos.ne'
    rw [mul_div_mul_left _ _ hqnC, ← Complex.exp_sub]
    congr 1; simp only [ψt, γ]; push_cast; ring
  have h0 : Complex.exp (Complex.I * ((θ_m + phasePhi r α : ℝ) : ℂ)) =
      -star u * ((u - m) / star (u - m)) := by
    rw [show Complex.I * ((θ_m + phasePhi r α : ℝ) : ℂ) =
      Complex.I * (θ_m : ℂ) + Complex.I * (phasePhi r α : ℂ) by push_cast; ring,
      Complex.exp_add, exp_I_phasePhi hr0 hr1 α]
    have hu_fact : u = Complex.exp (Complex.I * (θ_m : ℂ)) * Complex.exp (Complex.I * (α : ℂ)) := by
      rw [hu_eq, ← Complex.exp_add]; congr 1; push_cast; ring
    have hstar_u : star u = Complex.exp (-(Complex.I * (θ_m : ℂ))) * Complex.exp (-(Complex.I * (α : ℂ))) := by
      rw [hu_fact, Complex.star_def, map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
      simp [Complex.conj_I]
    have hstar_um : star (u - m) =
        Complex.exp (-(Complex.I * (θ_m : ℂ))) * Complex.exp (-(Complex.I * (α : ℂ))) *
          (1 - (r : ℂ) * Complex.exp (Complex.I * (α : ℂ))) := by
      rw [Complex.star_def, map_sub, hu_fact, hm, map_mul, map_mul, Complex.conj_ofReal,
        ← Complex.exp_conj, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
      have h1 : Complex.exp (-(Complex.I * (α : ℂ))) * Complex.exp (Complex.I * (α : ℂ)) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      linear_combination (r : ℂ) * Complex.exp (-(Complex.I * (θ_m : ℂ))) * h1
    have hne1 : 1 - (r : ℂ) * Complex.exp (Complex.I * (α : ℂ)) ≠ 0 := by
      intro h0'; have : ‖(r : ℂ) * Complex.exp (Complex.I * (α : ℂ))‖ = 1 := by
        rw [show (r : ℂ) * Complex.exp (Complex.I * (α : ℂ)) = 1 by linear_combination -h0', norm_one]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
        exp_I_norm, mul_one] at this; linarith
    rw [hstar_u, hstar_um, hu_fact, hm]
    have hexp1 : Complex.exp (-(Complex.I * (θ_m : ℂ))) ≠ 0 := Complex.exp_ne_zero _
    have hexp2 : Complex.exp (-(Complex.I * (α : ℂ))) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hne1, hexp1, hexp2]; ring
  have hsplit : Complex.exp (Complex.I * ((θ_m + phasePhi r α + ψt : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((θ_m + phasePhi r α : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (ψt : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hsplit, h0, hexp_ψ]
  have hq_eq : (u - m) * q = u - (m + t • h) := by
    simp only [q, w, Complex.real_smul]
    have hum_ne : u - m ≠ 0 := norm_ne_zero_iff.mp hum_pos.ne'
    field_simp [hum_ne]; ring
  have hqs_eq : star (u - m) * star q = star (u - (m + t • h)) := by
    rw [← star_mul, mul_comm, hq_eq]
  rw [← hqs_eq, ← hq_eq]
  have h1 : star (u - m) ≠ 0 := by
    intro h0'; have : ‖u - m‖ = 0 := by rw [← Complex.norm_conj]; simpa [Complex.star_def] using congrArg norm h0'
    linarith
  have h2 : star q ≠ 0 := by
    intro h0'; have : ‖q‖ = 0 := by rw [← Complex.norm_conj]; simpa [Complex.star_def] using congrArg norm h0'
    linarith
  field_simp [h1, h2]

/-- **Main Projection Gap Lower Bound**:
If `m = r * exp(I * θ_m)` (`0 < r < 1`), `m + t • h ∈ uCut n` for all `t ∈ [-1, 1]`,
`u = uVert n k = exp(I * (α + θ_m))`, and `‖h‖ ≤ ‖u - m‖ / 2`, then for EVERY integer `p : ℤ`,
`|(n / (2π)) * (θ_m + phasePhi r α) - p| ≥ (4 * n / (9 * π)) * |cross h (u - m)| / ‖u - m‖²`! -/
lemma proj_gap_lower_bound {n : ℕ} (hn : 4 ≤ n) {r θ_m : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {m h : ℂ} (hm : m = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)))
    (hseg : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h ∈ uCut n)
    (k : Fin n) (α : ℝ)
    (hu_eq : uVert n k = Complex.exp (Complex.I * ((α + θ_m : ℝ) : ℂ)))
    (hh_le : ‖h‖ ≤ ‖uVert n k - m‖ / 2) :
    ∀ p : ℤ,
      (4 * (n : ℝ) / (9 * Real.pi)) * |cross h (uVert n k - m)| / ‖uVert n k - m‖ ^ 2 ≤
        |(n : ℝ) / (2 * Real.pi) * (θ_m + phasePhi r α) - (p : ℝ)| := by
  let u := uVert n k
  have hu1 : ‖u‖ = 1 := uVert_norm n k
  have hum_pos : 0 < ‖u - m‖ := by
    have hlt := uCut_norm_lt_one (hseg 0 ⟨by norm_num, by norm_num⟩)
    simp only [zero_smul, add_zero] at hlt
    have : ‖u‖ - ‖m‖ ≤ ‖u - m‖ := norm_sub_norm_le u m
    linarith
  let w : ℂ := h / (u - m)
  have hw_le : ‖w‖ ≤ 1 / 2 := by
    simp only [w, norm_div]; rw [div_le_iff₀ hum_pos]; linarith
  let ψ : ℝ → ℝ := fun t => 2 * Real.arctan ((-t * w.im) / (1 - t * w.re))
  have h1tw_pos : ∀ t ∈ Icc (-1 : ℝ) 1, 1 / 2 ≤ 1 - t * w.re := by
    intro t ht
    have h1 : |t * w.re| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |t| * |w.re| ≤ 1 * (1 / 2) := mul_le_mul (abs_le.mpr ht) ((Complex.abs_re_le_norm w).trans hw_le) (abs_nonneg _) zero_le_one
        _ = 1 / 2 := one_mul _
    linarith [(abs_le.mp h1).2]
  have h1tw_norm_le : ∀ t ∈ Icc (-1 : ℝ) 1, ‖(1 : ℂ) - (t : ℂ) * w‖ ≤ 3 / 2 := by
    intro t ht
    have htri := norm_sub_le (1 : ℂ) ((t : ℂ) * w)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri
    calc ‖(1 : ℂ) - (t : ℂ) * w‖ ≤ 1 + |t| * ‖w‖ := htri
      _ ≤ 1 + 1 * (1 / 2) := by linarith [mul_le_mul (abs_le.mpr ht) hw_le (norm_nonneg w) zero_le_one]
      _ = 3 / 2 := by norm_num
  have hψ_deriv : ∀ t ∈ Icc (-1 : ℝ) 1,
      HasDerivAt ψ (-2 * w.im / ‖(1 : ℂ) - (t : ℂ) * w‖ ^ 2) t := by
    intro t ht
    have hd1 : 1 - t * w.re ≠ 0 := by linarith [h1tw_pos t ht]
    have hd2 : ‖(1 : ℂ) - (t : ℂ) * w‖ ^ 2 ≠ 0 := by
      have hre : ((1 : ℂ) - (t : ℂ) * w).re = 1 - t * w.re := by simp
      have hge : 1 / 2 ≤ ‖(1 : ℂ) - (t : ℂ) * w‖ := by
        have := Complex.abs_re_le_norm ((1 : ℂ) - (t : ℂ) * w)
        rw [hre, abs_of_pos (by linarith [h1tw_pos t ht])] at this; linarith [h1tw_pos t ht]
      positivity
    have hnum : HasDerivAt (fun s : ℝ => -s * w.im) (-w.im) t := by
      simpa using ((hasDerivAt_id t).neg).mul_const w.im
    have hden : HasDerivAt (fun s : ℝ => 1 - s * w.re) (-w.re) t := by
      have h1 := ((hasDerivAt_id t).mul_const w.re).const_sub 1
      exact h1.congr_deriv (by ring)
    have hq := hnum.div hden hd1
    have harc : HasDerivAt ψ _ t := ((Real.hasDerivAt_arctan _).comp t hq).const_mul 2
    refine harc.congr_deriv ?_
    have hnormsq : ‖(1 : ℂ) - (t : ℂ) * w‖ ^ 2 = (1 - t * w.re) ^ 2 + (-t * w.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have h1p : 1 + (-t * w.im / (1 - t * w.re)) ^ 2 =
        ‖(1 : ℂ) - (t : ℂ) * w‖ ^ 2 / (1 - t * w.re) ^ 2 := by
      rw [hnormsq]; field_simp [hd1]
    dsimp only [Pi.div_apply]
    rw [h1p]; field_simp [hd1, hd2]; ring
  have hz_proj_formula : ∀ t ∈ Icc (-1 : ℝ) 1,
      Complex.exp (Complex.I * ((θ_m + phasePhi r α + ψ t : ℝ) : ℂ)) =
        -star u * ((u - (m + t • h)) / star (u - (m + t • h))) := fun t ht =>
    proj_collinear_formula hr0 hr1 hu1 hum_pos hm hu_eq (by linarith [h1tw_pos t ht])
  have hcol : ∀ t ∈ Icc (-1 : ℝ) 1,
      let z_proj : ℂ := Complex.exp (Complex.I * ((θ_m + phasePhi r α + ψ t : ℝ) : ℂ))
      cross (z_proj - u) ((m + t • h) - u) = 0 := by
    intro t ht z_proj
    let z := m + t • h
    have hz_proj : z_proj = -star u * ((u - z) / star (u - z)) := hz_proj_formula t ht
    have hlt : ‖z‖ < 1 := uCut_norm_lt_one (hseg t ht)
    have huz_ne : u - z ≠ 0 := by
      intro h0'; rw [sub_eq_zero.mp h0'] at hu1; linarith
    have hs_ne : star (u - z) ≠ 0 := by
      intro h0'; have : ‖u - z‖ = 0 := by rw [← Complex.norm_conj]; simpa [Complex.star_def] using congrArg norm h0'
      exact huz_ne (norm_eq_zero.mp this)
    have hreal_mult : z_proj - u =
        ((-2 * (star u * (u - z)).re / ‖u - z‖ ^ 2 : ℝ) : ℂ) * (u - z) := by
      rw [hz_proj]
      have hadd : star u * (u - z) + u * star (u - z) = ((2 * (star u * (u - z)).re : ℝ) : ℂ) := by
        have hst : u * star (u - z) = star (star u * (u - z)) := by simp [mul_comm]
        rw [hst, Complex.star_def, Complex.add_conj]
      have hnormC : ((‖u - z‖ : ℂ) ^ 2) = (u - z) * star (u - z) := by
        rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm]; push_cast; rfl
      rw [show -star u * ((u - z) / star (u - z)) - u =
        -(star u * (u - z) + u * star (u - z)) / star (u - z) by field_simp [hs_ne]; ring, hadd]
      push_cast; rw [hnormC]; field_simp [hs_ne, huz_ne]
    rw [hreal_mult, show z - u = (-1 : ℝ) • (u - z) by simp]
    change cross ((-2 * (star u * (u - z)).re / ‖u - z‖ ^ 2) • (u - z)) ((-1 : ℝ) • (u - z)) = 0
    rw [cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero]
  let g : ℝ → ℝ := fun t => (n : ℝ) / (2 * Real.pi) * (θ_m + phasePhi r α + ψ t)
  have hg_avoid : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ p : ℤ, g t ≠ (p : ℝ) := by
    intro t ht p hgp
    dsimp only [g] at hgp
    have hproj_vert : Complex.exp (Complex.I * ((θ_m + phasePhi r α + ψ t : ℝ) : ℂ)) =
        uVert n ((p % (n : ℤ)).toNat) := by
      rw [uVert_emod (by omega) p]
      congr 2
      have harg : θ_m + phasePhi r α + ψ t = 2 * Real.pi * (p : ℝ) / n := by
        have hnR : (n : ℝ) ≠ 0 := by positivity
        field_simp [hnR, Real.pi_pos.ne'] at hgp ⊢; linarith
      exact_mod_cast harg
    have hcr0 := hcol t ht
    dsimp only at hcr0
    rw [hproj_vert] at hcr0
    let j : Fin n := ⟨(p % (n : ℤ)).toNat, Int.toNat_lt (Int.emod_nonneg _ (by omega)) |>.mpr
      (Int.emod_lt_of_pos _ (by omega))⟩
    by_cases hkj : k = j
    · have hjv : j.val = (p % (n : ℤ)).toNat := rfl
      have heq_u : Complex.exp (Complex.I * ((θ_m + phasePhi r α + ψ t : ℝ) : ℂ)) = u := by
        rw [hproj_vert, ← hjv, ← hkj]
      let z := m + t • h
      have hlt : ‖z‖ < 1 := uCut_norm_lt_one (hseg t ht)
      have hre_pos : 0 < (star u * (u - z)).re := by
        have h1 : (star u * (u - z)).re = 1 - dotC z u := by
          unfold dotC
          simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.star_def,
            Complex.conj_re, Complex.conj_im]
          have : u.re * u.re + u.im * u.im = 1 := by
            have := Complex.sq_norm u; rw [hu1, Complex.normSq_apply] at this; nlinarith
          linarith
        rw [h1]
        have hbd := (abs_le.mp (abs_dotC_le_mul_norm z u)).2
        rw [hu1, mul_one] at hbd; linarith
      have huz_ne : u - z ≠ 0 := by intro h0'; rw [sub_eq_zero.mp h0'] at hu1; linarith
      have hs_ne : star (u - z) ≠ 0 := by
        intro h0'; have : ‖u - z‖ = 0 := by rw [← Complex.norm_conj]; simpa [Complex.star_def] using congrArg norm h0'
        exact huz_ne (norm_eq_zero.mp this)
      have hform := hz_proj_formula t ht
      rw [heq_u] at hform
      have hsum0 : star u * (u - z) + u * star (u - z) = 0 := by
        have hmul : u * star (u - z) = -star u * (u - z) := by
          change u = -star u * ((u - z) / star (u - z)) at hform
          calc u * star (u - z)
              = (-star u * ((u - z) / star (u - z))) * star (u - z) := congrArg (· * star (u - z)) hform
            _ = -star u * (((u - z) / star (u - z)) * star (u - z)) := by ring
            _ = -star u * (u - z) := by rw [div_mul_cancel₀ _ hs_ne]
        linear_combination hmul
      have h2re : ((2 * (star u * (u - z)).re : ℝ) : ℂ) = 0 := by
        have hst : u * star (u - z) = star (star u * (u - z)) := by simp [mul_comm]
        rw [hst, Complex.star_def, Complex.add_conj] at hsum0
        exact_mod_cast hsum0
      have : 2 * (star u * (u - z)).re = 0 := by exact_mod_cast h2re
      linarith
    · exact ((mem_uCut_iff (by omega)).mp (hseg t ht)).2 k j hkj hcr0
  -- Now MVT on ψ gives |ψ 1| ≥ (8/9) |w.im| and |ψ (-1)| ≥ (8/9) |w.im| with opposite signs!
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hcont_g : ContinuousOn g (Icc (-1 : ℝ) 1) := by
    intro t ht
    have hderiv := (hψ_deriv t ht).const_add (θ_m + phasePhi r α) |>.const_mul ((n : ℝ) / (2 * Real.pi))
    exact hderiv.continuousAt.continuousWithinAt
  have hψ_mvt1 : ∃ c₁ ∈ Ioo (0 : ℝ) 1, (-2 * w.im / ‖(1 : ℂ) - (c₁ : ℂ) * w‖ ^ 2) = (ψ 1 - ψ 0) / (1 - 0) :=
    exists_hasDerivAt_eq_slope ψ _ (by norm_num : (0 : ℝ) < 1)
      (fun t ht => (hψ_deriv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => hψ_deriv t ⟨by linarith [ht.1], ht.2.le⟩)
  have hψ_mvt2 : ∃ c₂ ∈ Ioo (-1 : ℝ) 0, (-2 * w.im / ‖(1 : ℂ) - (c₂ : ℂ) * w‖ ^ 2) = (ψ 0 - ψ (-1)) / (0 - (-1)) :=
    exists_hasDerivAt_eq_slope ψ _ (by norm_num : (-1 : ℝ) < 0)
      (fun t ht => (hψ_deriv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
      (fun t ht => hψ_deriv t ⟨ht.1.le, by linarith [ht.2]⟩)
  rcases hψ_mvt1 with ⟨c₁, hc₁, hψ1'⟩
  rcases hψ_mvt2 with ⟨c₂, hc₂, hψ2'⟩
  have hψ1 : ψ 1 = -2 * w.im / ‖(1 : ℂ) - (c₁ : ℂ) * w‖ ^ 2 := by
    rw [hψ0, sub_zero, sub_zero, div_one] at hψ1'; exact hψ1'.symm
  have hψ2 : -ψ (-1) = -2 * w.im / ‖(1 : ℂ) - (c₂ : ℂ) * w‖ ^ 2 := by
    rw [hψ0, zero_sub, sub_neg_eq_add, zero_add, div_one] at hψ2'; exact hψ2'.symm
  have hψm1 : ψ (-1) = 2 * w.im / ‖(1 : ℂ) - (c₂ : ℂ) * w‖ ^ 2 := by
    linear_combination -hψ2
  have hd1_le : ‖(1 : ℂ) - (c₁ : ℂ) * w‖ ^ 2 ≤ 9 / 4 := by
    have := h1tw_norm_le c₁ ⟨by linarith [hc₁.1], hc₁.2.le⟩
    nlinarith [norm_nonneg ((1 : ℂ) - (c₁ : ℂ) * w)]
  have hd2_le : ‖(1 : ℂ) - (c₂ : ℂ) * w‖ ^ 2 ≤ 9 / 4 := by
    have := h1tw_norm_le c₂ ⟨hc₂.1.le, by linarith [hc₂.2]⟩
    nlinarith [norm_nonneg ((1 : ℂ) - (c₂ : ℂ) * w)]
  have hd1_pos : 0 < ‖(1 : ℂ) - (c₁ : ℂ) * w‖ ^ 2 := by
    have hre : ((1 : ℂ) - (c₁ : ℂ) * w).re = 1 - c₁ * w.re := by simp
    have := Complex.abs_re_le_norm ((1 : ℂ) - (c₁ : ℂ) * w)
    have hp := h1tw_pos c₁ ⟨by linarith [hc₁.1], hc₁.2.le⟩
    rw [hre, abs_of_pos (by linarith)] at this
    have hpos : 0 < ‖(1 : ℂ) - (c₁ : ℂ) * w‖ := by linarith
    positivity
  have hd2_pos : 0 < ‖(1 : ℂ) - (c₂ : ℂ) * w‖ ^ 2 := by
    have hre : ((1 : ℂ) - (c₂ : ℂ) * w).re = 1 - c₂ * w.re := by simp
    have := Complex.abs_re_le_norm ((1 : ℂ) - (c₂ : ℂ) * w)
    have hp := h1tw_pos c₂ ⟨hc₂.1.le, by linarith [hc₂.2]⟩
    rw [hre, abs_of_pos (by linarith)] at this
    have hpos : 0 < ‖(1 : ℂ) - (c₂ : ℂ) * w‖ := by linarith
    positivity
  have hwim : |w.im| = |cross h (u - m)| / ‖u - m‖ ^ 2 := by
    have : w.im = -cross h (u - m) / ‖u - m‖ ^ 2 := by
      simp only [w, Complex.div_im, Complex.sq_norm, Complex.normSq_apply, cross]; ring
    rw [this, abs_div, abs_neg, abs_of_pos (by positivity : 0 < ‖u - m‖ ^ 2)]
  have hbound : (8 / 9 : ℝ) * |w.im| ≤ min |ψ 1| |ψ (-1)| := by
    apply le_min
    · rw [hψ1, abs_div, abs_of_pos hd1_pos, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [le_div_iff₀ hd1_pos]; nlinarith [abs_nonneg w.im]
    · rw [hψm1, abs_div, abs_of_pos hd2_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [le_div_iff₀ hd2_pos]; nlinarith [abs_nonneg w.im]
  -- Since ψ 1 and ψ (-1) have opposite signs (or both 0), g 0 lies strictly between g (-1) and g 1
  -- with margin ≥ (n / (2π)) * (8/9) * |w.im| = (4 n / (9 π)) * |cross h (u - m)| / ‖u - m‖²!
  intro p
  have hg0 : g 0 = (n : ℝ) / (2 * Real.pi) * (θ_m + phasePhi r α) := by simp [g, hψ0]
  rw [← hg0]
  have hmargin : (4 * (n : ℝ) / (9 * Real.pi)) * |cross h (u - m)| / ‖u - m‖ ^ 2 ≤
      (n : ℝ) / (2 * Real.pi) * min |ψ 1| |ψ (-1)| := by
    have : (4 * (n : ℝ) / (9 * Real.pi)) * |cross h (u - m)| / ‖u - m‖ ^ 2 =
        (n : ℝ) / (2 * Real.pi) * ((8 / 9 : ℝ) * |w.im|) := by
      rw [hwim]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left hbound (by positivity)
  refine hmargin.trans ?_
  by_contra hlt; push_neg at hlt
  -- Then p lies between g (-1) and g 1, contradicting hg_avoid via IVT!
  have h1 : |g 0 - p| < (n : ℝ) / (2 * Real.pi) * |ψ 1| := lt_of_lt_of_le hlt
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have h2 : |g 0 - p| < (n : ℝ) / (2 * Real.pi) * |ψ (-1)| := lt_of_lt_of_le hlt
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  have hg1_sub : g 1 - g 0 = (n : ℝ) / (2 * Real.pi) * ψ 1 := by simp only [g, hψ0]; ring
  have hgm1_sub : g (-1) - g 0 = (n : ℝ) / (2 * Real.pi) * ψ (-1) := by simp only [g, hψ0]; ring
  rcases le_or_gt 0 w.im with hw0 | hw0
  · have hψ1_le : ψ 1 ≤ 0 := by rw [hψ1]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd1_pos.le
    have hψm1_ge : 0 ≤ ψ (-1) := by
      rw [hψm1]; exact div_nonneg (by linarith) hd2_pos.le
    rw [abs_of_nonpos hψ1_le] at h1
    rw [abs_of_nonneg hψm1_ge] at h2
    have hlo : g 1 ≤ (p : ℝ) := by linarith [(abs_le.mp h1.le).2]
    have hhi : (p : ℝ) ≤ g (-1) := by linarith [(abs_le.mp h2.le).1]
    rcases intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1) hcont_g ⟨hlo, hhi⟩ with ⟨t, ht, hgt⟩
    exact hg_avoid t ht p hgt
  · have hψ1_ge : 0 ≤ ψ 1 := by rw [hψ1]; exact div_nonneg (by linarith) hd1_pos.le
    have hψm1_le : ψ (-1) ≤ 0 := by
      rw [hψm1]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd2_pos.le
    rw [abs_of_nonneg hψ1_ge] at h1
    rw [abs_of_nonpos hψm1_le] at h2
    have hlo : g (-1) ≤ (p : ℝ) := by linarith [(abs_le.mp h2.le).2]
    have hhi : (p : ℝ) ≤ g 1 := by linarith [(abs_le.mp h1.le).1]
    rcases intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont_g ⟨hlo, hhi⟩ with ⟨t, ht, hgt⟩
    exact hg_avoid t ht p hgt

/-! ## Section 7: Discrete Second-Difference Zero-Distance Lemma -/

/-- **20-Line Discrete Second-Difference Zero-Distance Lemma**:
If `Φ : ℕ → ℝ` has `λ ≤ Δ² Φ(j) ≤ Λ` for all `j + 2 ≤ M` (`0 < λ ≤ Λ < 1 / 64`),
and `Φ(1) - Φ(0) ≤ m + ε/2` and `m + 2ε ≤ Φ(M) - Φ(M - 1)` where `ε = 2 √Λ`,
then there exist `k ≤ M` and `p : ℤ` such that `|Φ(k) - p| ≤ ε`. -/
lemma dsd_zero_dist {Φ : ℕ → ℝ} {M : ℕ} (hM : 2 ≤ M) {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam_ge : lam ≤ Lam) (hLam_lt : Lam < 1 / 64)
    (h2 : ∀ j : ℕ, j + 2 ≤ M → lam ≤ Φ (j + 2) - 2 * Φ (j + 1) + Φ j ∧
      Φ (j + 2) - 2 * Φ (j + 1) + Φ j ≤ Lam)
    (m : ℤ)
    (hlo : Φ 1 - Φ 0 ≤ (m : ℝ) + Real.sqrt Lam)
    (hhi : (m : ℝ) + 4 * Real.sqrt Lam ≤ Φ M - Φ (M - 1)) :
    ∃ (k : ℕ) (p : ℤ), k ≤ M ∧ |Φ k - (p : ℝ)| ≤ 2 * Real.sqrt Lam := by
  let ε : ℝ := 2 * Real.sqrt Lam
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hLam_ge
  have hsq_pos : 0 < Real.sqrt Lam := Real.sqrt_pos.mpr hLam_pos
  have hsq_lt : Real.sqrt Lam < 1 / 8 := by
    have : Real.sqrt Lam < Real.sqrt (1 / 64) := Real.sqrt_lt_sqrt hLam_pos.le hLam_lt
    rwa [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hLam_lt_eps2 : Lam < ε / 2 := by
    simp only [ε]; nlinarith [Real.sq_sqrt hLam_pos.le]
  let d : ℕ → ℝ := fun j => Φ (j + 1) - Φ j - (m : ℝ)
  have hd_step : ∀ j, j + 1 ≤ M - 1 → lam ≤ d (j + 1) - d j ∧ d (j + 1) - d j ≤ Lam := by
    intro j hj
    have h := h2 j (by omega)
    have heq : d (j + 1) - d j = Φ (j + 2) - 2 * Φ (j + 1) + Φ j := by simp only [d]; ring
    rw [heq]; exact h
  have hd_mono : ∀ a b, a ≤ b → b ≤ M - 1 → d a ≤ d b := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have h1 := ih (by omega) (by omega)
        have h2 := (hd_step b (by omega)).1
        linarith
  have hd_lip : ∀ a b, a ≤ b → b ≤ M - 1 → d b - d a ≤ ((b - a : ℕ) : ℝ) * Lam := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]; simp
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have h1 := ih (by omega) (by omega)
        have h2 := (hd_step b (by omega)).2
        have hsub : ((b + 1 - a : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + 1 := by
          have : b + 1 - a = (b - a) + 1 := by omega
          rw [this]; push_cast; ring
        rw [hsub]; nlinarith
  have hd0 : d 0 ≤ ε / 2 := by simp only [d, ε]; linarith
  have hdM : 2 * ε ≤ d (M - 1) := by
    simp only [d, ε]; rw [Nat.sub_add_cancel (by omega)]; linarith
  -- Let k₀ be the first j ≤ M - 1 with ε / 2 ≤ d j
  let S0 : Finset ℕ := (Finset.range M).filter (fun j => ε / 2 ≤ d j)
  have hS0_ne : S0.Nonempty := ⟨M - 1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by linarith⟩⟩
  let k₀ : ℕ := S0.min' hS0_ne
  have hk0_mem := Finset.min'_mem S0 hS0_ne
  have hk0_lt : k₀ < M := Finset.mem_range.mp (Finset.mem_filter.mp hk0_mem).1
  have hk0_ge : ε / 2 ≤ d k₀ := (Finset.mem_filter.mp hk0_mem).2
  have hk0_le : d k₀ ≤ ε := by
    by_cases h0 : k₀ = 0
    · rw [h0]; linarith
    · have hprev_not : ¬ (ε / 2 ≤ d (k₀ - 1)) := by
        intro hge
        have hmem : k₀ - 1 ∈ S0 := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hge⟩
        have := Finset.min'_le S0 (k₀ - 1) hmem; omega
      have hstep := (hd_step (k₀ - 1) (by omega)).2
      rw [Nat.sub_add_cancel (by omega)] at hstep
      linarith
  -- Let k₁ be the first j ∈ [k₀, M - 1] with 2 * ε ≤ d j
  let S1 : Finset ℕ := (Finset.Icc k₀ (M - 1)).filter (fun j => 2 * ε ≤ d j)
  have hS1_ne : S1.Nonempty := ⟨M - 1, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hdM⟩⟩
  let k₁ : ℕ := S1.min' hS1_ne
  have hk1_mem := Finset.min'_mem S1 hS1_ne
  have hk1_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk1_mem).1
  have hk1_ge : 2 * ε ≤ d k₁ := (Finset.mem_filter.mp hk1_mem).2
  have hk_diff_ge : ε / Lam ≤ ((k₁ - k₀ : ℕ) : ℝ) := by
    have hlip := hd_lip k₀ k₁ hk1_icc.1 hk1_icc.2
    rw [div_le_iff₀ hLam_pos]; linarith
  -- Define g(j) = Φ(j) - m * j; on [k₀, k₁], each step is in [ε/2, 2ε], and g(k₁) - g(k₀) ≥ 2 > 1!
  let g : ℕ → ℝ := fun j => Φ j - (m : ℝ) * (j : ℝ)
  have hg_step : ∀ j, k₀ ≤ j → j < k₁ → ε / 2 ≤ g (j + 1) - g j ∧ g (j + 1) - g j < 2 * ε := by
    intro j hj0 hj1
    have heq : g (j + 1) - g j = d j := by simp only [g, d]; push_cast; ring
    rw [heq]
    constructor
    · exact hk0_ge.trans (hd_mono k₀ j hj0 (by omega))
    · by_contra hge; push_neg at hge
      have hmem : j ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj0, by omega⟩, hge⟩
      have := Finset.min'_le S1 j hmem; omega
  have hg_advance : 2 ≤ g k₁ - g k₀ := by
    have htel : ∀ t : ℕ, k₀ + t ≤ k₁ → (t : ℝ) * (ε / 2) ≤ g (k₀ + t) - g k₀ := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have h1 := ih (by omega)
        have h2 := (hg_step (k₀ + t) (by omega) (by omega)).1
        have hadd : k₀ + (t + 1) = (k₀ + t) + 1 := by omega
        rw [hadd]; push_cast; linarith
    have h1 := htel (k₁ - k₀) (by omega)
    rw [Nat.add_sub_of_le hk1_icc.1] at h1
    have h2 : (ε / Lam) * (ε / 2) ≤ ((k₁ - k₀ : ℕ) : ℝ) * (ε / 2) :=
      mul_le_mul_of_nonneg_right hk_diff_ge (by linarith)
    have h3 : (ε / Lam) * (ε / 2) = 2 := by
      simp only [ε]; field_simp [hLam_pos.ne']
      nlinarith [Real.sq_sqrt hLam_pos.le]
    linarith
  -- Let q := ⌈g k₀⌉; then g k₀ ≤ q < g k₀ + 1 < g k₁!
  let q : ℤ := ⌈g k₀⌉
  have hq0 : g k₀ ≤ (q : ℝ) := Int.le_ceil _
  have hq1 : (q : ℝ) < g k₁ := by linarith [Int.ceil_lt_add_one (g k₀)]
  let S2 : Finset ℕ := (Finset.Icc k₀ k₁).filter (fun j => (q : ℝ) ≤ g j)
  have hS2_ne : S2.Nonempty := ⟨k₁, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hk1_icc.1, le_rfl⟩, hq1.le⟩⟩
  let k : ℕ := S2.min' hS2_ne
  have hk_mem := Finset.min'_mem S2 hS2_ne
  have hk_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1
  have hk_ge : (q : ℝ) ≤ g k := (Finset.mem_filter.mp hk_mem).2
  by_cases hkeq : k = k₀
  · refine ⟨k₀, q + m * (k₀ : ℤ), by omega, ?_⟩
    have hgk0 : g k₀ = (q : ℝ) := le_antisymm hq0 (hkeq ▸ hk_ge)
    have hsub : Φ k₀ - ((q + m * (k₀ : ℤ) : ℤ) : ℝ) = g k₀ - (q : ℝ) := by simp only [g]; push_cast; ring
    rw [hsub, hgk0, sub_self, abs_zero]; linarith
  · have hprev_lt : g (k - 1) < (q : ℝ) := by
      by_contra hge; push_neg at hge
      have hmem : k - 1 ∈ S2 := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩
      have := Finset.min'_le S2 (k - 1) hmem; omega
    have hstep := (hg_step (k - 1) (by omega) (by omega)).2
    rw [Nat.sub_add_cancel (by omega)] at hstep
    by_cases hclose : g k - (q : ℝ) ≤ ε
    · refine ⟨k, q + m * (k : ℤ), by omega, ?_⟩
      have hsub : Φ k - ((q + m * (k : ℤ) : ℤ) : ℝ) = g k - (q : ℝ) := by simp only [g]; push_cast; ring
      rw [hsub, abs_of_nonneg (by linarith)]; exact hclose
    · refine ⟨k - 1, q + m * ((k - 1 : ℕ) : ℤ), by omega, ?_⟩
      have hsub : Φ (k - 1) - ((q + m * ((k - 1 : ℕ) : ℤ) : ℤ) : ℝ) = g (k - 1) - (q : ℝ) := by
        simp only [g]; push_cast; ring
      rw [hsub, abs_of_neg (by linarith)]; linarith

/-! ### Continuous-to-Discrete Wrapper `dsd_interval_width` -/

lemma norm_exp_sub_r_sq (r α : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) - (r : ℂ)‖ ^ 2 = 1 - 2 * r * Real.cos α + r ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have he : (Complex.exp (Complex.I * (α : ℂ))).re = Real.cos α ∧
      (Complex.exp (Complex.I * (α : ℂ))).im = Real.sin α := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, he.1, he.2, sub_zero]
  nlinarith [Real.sin_sq_add_cos_sq α]

lemma dsd_interval_width {n : ℕ} (hn : 10 ^ 8 ≤ n) {r θ_m : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hθ_m : |θ_m| ≤ Real.pi / n)
    {m h₁ h₂ : ℂ} (hm : m = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)))
    (hseg₁ : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₁ ∈ uCut n)
    (hseg₂ : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₂ ∈ uCut n)
    (hh₁ : ‖h₁‖ ≤ 3 / (n : ℝ)) (hh₂ : ‖h₂‖ ≤ 3 / (n : ℝ))
    (q : ℕ) (hq : 1 ≤ q) (m_int : ℤ)
    {a_lo a_hi pp_lo pp_hi dist_lo dist_hi : ℝ}
    (ha_lo_pos : Real.pi / n < a_lo) (ha_hi_lt : a_hi < Real.pi)
    (hspan : a_lo + 6 * (2 * Real.pi * (q : ℝ) / n) ≤ a_hi)
    (hpp_lo : 0 < pp_lo) (hpp_hi : pp_lo ≤ pp_hi)
    (hdist_lo : 6 / (n : ℝ) ≤ dist_lo) (hdist_hi : dist_lo ≤ dist_hi)
    (hpp_bd : ∀ α ∈ Icc a_lo a_hi, pp_lo ≤ -phasePhi'' r α ∧ -phasePhi'' r α ≤ pp_hi)
    (hdist_bd : ∀ α ∈ Icc a_lo a_hi,
      dist_lo ≤ ‖Complex.exp (Complex.I * (α : ℂ)) - (r : ℂ)‖ ∧
      ‖Complex.exp (Complex.I * (α : ℂ)) - (r : ℂ)‖ ≤ dist_hi)
    (hLam_lt : (2 * Real.pi * (q : ℝ) ^ 2 / n) * pp_hi < 1 / 64)
    (hslope_hi : (m_int : ℝ) - Real.sqrt ((2 * Real.pi * (q : ℝ) ^ 2 / n) * pp_hi) ≤
      (q : ℝ) * phasePhi' r (a_lo + 2 * (2 * Real.pi * (q : ℝ) / n)))
    (hslope_lo : (q : ℝ) * phasePhi' r (a_hi - 3 * (2 * Real.pi * (q : ℝ) / n)) ≤
      (m_int : ℝ) - 4 * Real.sqrt ((2 * Real.pi * (q : ℝ) ^ 2 / n) * pp_hi)) :
    ∃ α ∈ Icc a_lo a_hi,
      let v : ℂ := Complex.exp (Complex.I * ((α + θ_m : ℝ) : ℂ)) - m
      let e : ℂ := ((1 / ‖v‖ : ℝ) : ℂ) * v
      |cross h₁ e| ≤ (9 * Real.pi / (2 * n)) *
        Real.sqrt ((2 * Real.pi * (q : ℝ) ^ 2 / n) * pp_hi) * dist_hi ∧
      |cross h₂ e| ≤ (9 * Real.pi / (2 * n)) *
        Real.sqrt ((2 * Real.pi * (q : ℝ) ^ 2 / n) * pp_hi) * dist_hi := by
  let step : ℝ := 2 * Real.pi * (q : ℝ) / n
  have hstep_pos : 0 < step := by positivity
  have h2pin_pos : 0 < 2 * Real.pi / n := by positivity
  let k_start : ℕ := Nat.ceil ((a_lo + θ_m) / (2 * Real.pi / n))
  have ha_lo_θ_pos : 0 < a_lo + θ_m := by linarith [(abs_le.mp hθ_m).1]
  have hk_lo : a_lo ≤ (k_start : ℝ) * (2 * Real.pi / n) - θ_m := by
    have h1 := Nat.le_ceil ((a_lo + θ_m) / (2 * Real.pi / n))
    have h2 : a_lo + θ_m ≤ (k_start : ℝ) * (2 * Real.pi / n) := by
      rwa [div_le_iff₀ h2pin_pos] at h1
    linarith
  have hk_hi : (k_start : ℝ) * (2 * Real.pi / n) - θ_m < a_lo + 2 * Real.pi / n := by
    have h1 : (k_start : ℝ) < (a_lo + θ_m) / (2 * Real.pi / n) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg ha_lo_θ_pos.le h2pin_pos.le)
    have h2 : (k_start : ℝ) * (2 * Real.pi / n) < a_lo + θ_m + 2 * Real.pi / n := by
      have := mul_lt_mul_of_pos_right h1 h2pin_pos
      rwa [add_mul, div_mul_cancel₀ _ h2pin_pos.ne', one_mul] at this
    linarith
  let α_grid : ℕ → ℝ := fun j => ((k_start + q * j : ℕ) : ℝ) * (2 * Real.pi / n) - θ_m
  have hα_step : ∀ j : ℕ, α_grid (j + 1) = α_grid j + step := by
    intro j; simp only [α_grid, step]; push_cast; ring
  have hα_form : ∀ j : ℕ, α_grid j = α_grid 0 + (j : ℝ) * step := by
    intro j; simp only [α_grid, step]; push_cast; ring
  have hα0_le : α_grid 0 ≤ a_lo + step := by
    have h1 : 2 * Real.pi / n ≤ step := by
      simp only [step]; have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have : 2 * Real.pi * (q : ℝ) / n = (q : ℝ) * (2 * Real.pi / n) := by ring
      rw [this]; nlinarith
    simp only [α_grid, mul_zero, add_zero]; linarith
  let M : ℕ := Nat.floor ((a_hi - α_grid 0) / step)
  have hdiff_ge : 5 * step ≤ a_hi - α_grid 0 := by linarith
  have hM_ge : 5 ≤ M := by
    apply Nat.le_floor
    rw [le_div_iff₀ hstep_pos]; push_cast; linarith
  have hαM_le : α_grid M ≤ a_hi := by
    rw [hα_form]
    have h1 : (M : ℝ) ≤ (a_hi - α_grid 0) / step := Nat.floor_le (div_nonneg (by linarith) hstep_pos.le)
    have h2 : (M : ℝ) * step ≤ a_hi - α_grid 0 := (le_div_iff₀ hstep_pos).mp h1
    linarith
  have hαM_ge : a_hi - step < α_grid M := by
    rw [hα_form]
    have h1 : (a_hi - α_grid 0) / step < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 := mul_lt_mul_of_pos_right h1 hstep_pos
    rw [div_mul_cancel₀ _ hstep_pos.ne', add_mul, one_mul] at h2; linarith
  have hα_in : ∀ j ≤ M, α_grid j ∈ Icc a_lo a_hi := by
    intro j hj
    constructor
    · rw [hα_form]; have : 0 ≤ (j : ℝ) * step := by positivity
      have h0 : a_lo ≤ α_grid 0 := by simpa [α_grid] using hk_lo
      linarith
    · have : α_grid j ≤ α_grid M := by
        rw [hα_form j, hα_form M]
        have hjR : (j : ℝ) ≤ M := by exact_mod_cast hj
        nlinarith
      linarith
  -- Define Φ(j) = -(n / (2π)) * (θ_m + phasePhi r (α_grid j))
  let Φ : ℕ → ℝ := fun j => -((n : ℝ) / (2 * Real.pi) * (θ_m + phasePhi r (α_grid j)))
  let lam : ℝ := (2 * Real.pi * (q : ℝ) ^ 2 / n) * pp_lo
  let Lam : ℝ := (2 * Real.pi * (q : ℝ) ^ 2 / n) * pp_hi
  have hΦ_diff1 : ∀ j, j + 1 ≤ M → ∃ ξ ∈ Ioo (α_grid j) (α_grid (j + 1)),
      Φ (j + 1) - Φ j = -(q : ℝ) * phasePhi' r ξ := by
    intro j hj
    have hlt : α_grid j < α_grid (j + 1) := by rw [hα_step]; linarith
    rcases exists_hasDerivAt_eq_slope (phasePhi r) (phasePhi' r) hlt
      (fun x _ => (hasDerivAt_phasePhi hr0.le hr1 x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_phasePhi hr0.le hr1 x) with ⟨ξ, hξ, hslope⟩
    refine ⟨ξ, hξ, ?_⟩
    have hsub : α_grid (j + 1) - α_grid j = step := by rw [hα_step]; ring
    rw [hsub, eq_div_iff hstep_pos.ne'] at hslope
    have hdiff : Φ (j + 1) - Φ j = -((n : ℝ) / (2 * Real.pi)) * (phasePhi r (α_grid (j + 1)) - phasePhi r (α_grid j)) := by
      simp only [Φ]; ring
    rw [hdiff, ← hslope]
    simp only [step]; field_simp [Real.pi_pos.ne', show (n : ℝ) ≠ 0 by positivity]
  have hΦ_diff2 : ∀ j, j + 2 ≤ M → lam ≤ Φ (j + 2) - 2 * Φ (j + 1) + Φ j ∧
      Φ (j + 2) - 2 * Φ (j + 1) + Φ j ≤ Lam := by
    intro j hj
    let g : ℝ → ℝ := fun t => phasePhi r (α_grid j + step + t) - phasePhi r (α_grid j + t)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (phasePhi' r (α_grid j + step + t) - phasePhi' r (α_grid j + t)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => α_grid j + step + s) 1 t :=
        (hasDerivAt_id t).const_add (α_grid j + step)
      have h2 : HasDerivAt (fun s : ℝ => α_grid j + s) 1 t :=
        (hasDerivAt_id t).const_add (α_grid j)
      have d1 := ((hasDerivAt_phasePhi hr0.le hr1 _).comp t h1).congr_deriv (mul_one _)
      have d2 := ((hasDerivAt_phasePhi hr0.le hr1 _).comp t h2).congr_deriv (mul_one _)
      exact d1.sub d2
    rcases exists_hasDerivAt_eq_slope g _ hstep_pos
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => hg_deriv t) with ⟨t₁, ht₁, hg1⟩
    rw [sub_zero, eq_div_iff hstep_pos.ne'] at hg1
    have hg_eq : g step - g 0 = phasePhi r (α_grid (j + 2)) - 2 * phasePhi r (α_grid (j + 1)) + phasePhi r (α_grid j) := by
      simp only [g, add_zero, hα_step]; ring
    have hlt2 : α_grid j + t₁ < α_grid j + step + t₁ := by linarith
    rcases exists_hasDerivAt_eq_slope (phasePhi' r) (phasePhi'' r) hlt2
      (fun x _ => (hasDerivAt_phasePhi' hr0.le hr1 x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_phasePhi' hr0.le hr1 x) with ⟨η, hη, hg2⟩
    have hsub2 : α_grid j + step + t₁ - (α_grid j + t₁) = step := by ring
    rw [hsub2, eq_div_iff hstep_pos.ne'] at hg2
    have hη_in : η ∈ Icc a_lo a_hi := by
      have hj0 := hα_in j (by omega)
      have hj2 := hα_in (j + 2) (by omega)
      have h2eq : α_grid (j + 2) = α_grid j + 2 * step := by rw [hα_step, hα_step]; ring
      exact ⟨by linarith [hj0.1, ht₁.1, hη.1], by linarith [hj2.2, ht₁.2, hη.2, h2eq]⟩
    have hΦ2_eq : Φ (j + 2) - 2 * Φ (j + 1) + Φ j =
        (2 * Real.pi * (q : ℝ) ^ 2 / n) * (-phasePhi'' r η) := by
      have h1 : Φ (j + 2) - 2 * Φ (j + 1) + Φ j =
          -((n : ℝ) / (2 * Real.pi)) * (g step - g 0) := by
        rw [hg_eq]; simp only [Φ]; ring
      rw [h1, ← hg1, ← hg2]
      simp only [step]; field_simp [Real.pi_pos.ne', show (n : ℝ) ≠ 0 by positivity]
    rw [hΦ2_eq]
    have hpp := hpp_bd η hη_in
    constructor
    · exact mul_le_mul_of_nonneg_left hpp.1 (by positivity)
    · exact mul_le_mul_of_nonneg_left hpp.2 (by positivity)
  have hfp_anti : ∀ x ∈ Icc a_lo a_hi, ∀ y ∈ Icc a_lo a_hi, x ≤ y → phasePhi' r y ≤ phasePhi' r x := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · rcases exists_hasDerivAt_eq_slope (phasePhi' r) (phasePhi'' r) hlt
        (fun z _ => (hasDerivAt_phasePhi' hr0.le hr1 z).continuousAt.continuousWithinAt)
        (fun z _ => hasDerivAt_phasePhi' hr0.le hr1 z) with ⟨ζ, hζ, hval⟩
      have hζ_in : ζ ∈ Icc a_lo a_hi := ⟨by linarith [hx.1, hζ.1], by linarith [hy.2, hζ.2]⟩
      have hneg : phasePhi'' r ζ < 0 := by linarith [(hpp_bd ζ hζ_in).1]
      have hdiff_pos : 0 < y - x := by linarith
      rw [eq_div_iff hdiff_pos.ne'] at hval
      nlinarith
  have hlo : Φ 1 - Φ 0 ≤ ((-m_int : ℤ) : ℝ) + Real.sqrt Lam := by
    rcases hΦ_diff1 0 (by omega) with ⟨ξ, hξ, hval⟩
    rw [hval]
    have hξ_le : ξ ≤ a_lo + 2 * step := by
      have := hξ.2; rw [hα_step] at this; linarith [hα0_le]
    have hξ_in : ξ ∈ Icc a_lo a_hi :=
      ⟨by linarith [(hα_in 0 (by omega)).1, hξ.1], by linarith [(hα_in 1 (by omega)).2, hξ.2]⟩
    have ha2_in : a_lo + 2 * step ∈ Icc a_lo a_hi := ⟨by linarith, by linarith⟩
    have hfp := hfp_anti ξ hξ_in (a_lo + 2 * step) ha2_in hξ_le
    have hmul : (q : ℝ) * phasePhi' r (a_lo + 2 * step) ≤ (q : ℝ) * phasePhi' r ξ :=
      mul_le_mul_of_nonneg_left hfp (Nat.cast_nonneg q)
    push_cast; linarith
  have hhi : ((-m_int : ℤ) : ℝ) + 4 * Real.sqrt Lam ≤ Φ M - Φ (M - 1) := by
    have hM1 : M - 1 + 1 = M := by omega
    rcases hΦ_diff1 (M - 1) (by omega) with ⟨ξ, hξ, hval⟩
    rw [hM1] at hval hξ
    rw [hval]
    have hξ_ge : a_hi - 3 * step ≤ ξ := by
      have h1 : α_grid M = α_grid (M - 1) + step := by rw [← hα_step (M - 1), hM1]
      linarith [hξ.1, hαM_ge]
    have hξ_in : ξ ∈ Icc a_lo a_hi :=
      ⟨by linarith [(hα_in (M - 1) (by omega)).1, hξ.1], by linarith [(hα_in M le_rfl).2, hξ.2]⟩
    have ha3_in : a_hi - 3 * step ∈ Icc a_lo a_hi := ⟨by linarith, by linarith⟩
    have hfp := hfp_anti (a_hi - 3 * step) ha3_in ξ hξ_in hξ_ge
    have hmul : (q : ℝ) * phasePhi' r ξ ≤ (q : ℝ) * phasePhi' r (a_hi - 3 * step) :=
      mul_le_mul_of_nonneg_left hfp (Nat.cast_nonneg q)
    push_cast; linarith
  -- Apply dsd_zero_dist!
  rcases dsd_zero_dist (by omega : 2 ≤ M) (by positivity : 0 < lam)
    (mul_le_mul_of_nonneg_left hpp_hi (by positivity)) hLam_lt hΦ_diff2 (-m_int) hlo hhi
    with ⟨j, p, hj_le, hclose⟩
  have hαj_in : α_grid j ∈ Icc a_lo a_hi := hα_in j hj_le
  refine ⟨α_grid j, hαj_in, ?_⟩
  let k_idx : Fin n := ⟨(k_start + q * j) % n, Nat.mod_lt _ (by omega)⟩
  have hu_eq : uVert n k_idx = Complex.exp (Complex.I * ((α_grid j + θ_m : ℝ) : ℂ)) := by
    simp only [k_idx, α_grid, sub_add_cancel]
    rw [uVert_mod (by omega), uVert_eq_exp_I]
    congr 2; push_cast; ring
  have hv_eq : Complex.exp (Complex.I * ((α_grid j + θ_m : ℝ) : ℂ)) - m = uVert n k_idx - m := by
    rw [hu_eq]
  have hnorm_v : ‖uVert n k_idx - m‖ = ‖Complex.exp (Complex.I * ((α_grid j : ℝ) : ℂ)) - (r : ℂ)‖ := by
    rw [hu_eq, hm]
    have hfact : Complex.exp (Complex.I * ((α_grid j + θ_m : ℝ) : ℂ)) -
        ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)) =
        Complex.exp (Complex.I * (θ_m : ℂ)) * (Complex.exp (Complex.I * ((α_grid j : ℝ) : ℂ)) - (r : ℂ)) := by
      have h1 : Complex.exp (Complex.I * ((α_grid j + θ_m : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (θ_m : ℂ)) * Complex.exp (Complex.I * ((α_grid j : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [mul_sub, ← h1, mul_comm ((r : ℝ) : ℂ)]
    rw [hfact, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hd_bd := hdist_bd (α_grid j) hαj_in
  have hd_pos : 0 < ‖uVert n k_idx - m‖ := by
    rw [hnorm_v]; linarith [hd_bd.1, hdist_lo, show (0 : ℝ) < 6 / n by positivity]
  have hclose' : |(n : ℝ) / (2 * Real.pi) * (θ_m + phasePhi r (α_grid j)) - ((-p : ℤ) : ℝ)| ≤
      2 * Real.sqrt Lam := by
    have heq : (n : ℝ) / (2 * Real.pi) * (θ_m + phasePhi r (α_grid j)) - ((-p : ℤ) : ℝ) =
        -(Φ j - (p : ℝ)) := by simp only [Φ]; push_cast; ring
    rw [heq, abs_neg]; exact hclose
  have hbd_of : ∀ h : ℂ, (∀ t ∈ Icc (-1 : ℝ) 1, m + t • h ∈ uCut n) → ‖h‖ ≤ 3 / (n : ℝ) →
      |cross h (((1 / ‖uVert n k_idx - m‖ : ℝ) : ℂ) * (uVert n k_idx - m))| ≤
        (9 * Real.pi / (2 * n)) * Real.sqrt Lam * dist_hi := by
    intro h hseg hh
    have hh_half : ‖h‖ ≤ ‖uVert n k_idx - m‖ / 2 := by
      rw [hnorm_v]
      linarith [hd_bd.1, hdist_lo, show (6 / (n : ℝ)) / 2 = 3 / (n : ℝ) by ring]
    have hgap := (proj_gap_lower_bound (by omega) hr0.le hr1 hm hseg k_idx (α_grid j) hu_eq hh_half (-p)).trans hclose'
    have hcr_smul : cross h (((1 / ‖uVert n k_idx - m‖ : ℝ) : ℂ) * (uVert n k_idx - m)) =
        (1 / ‖uVert n k_idx - m‖) * cross h (uVert n k_idx - m) := by
      change cross h ((1 / ‖uVert n k_idx - m‖) • (uVert n k_idx - m)) = _
      exact cross_smul_right _ _ _
    rw [hcr_smul, abs_mul, abs_of_pos (div_pos one_pos hd_pos), one_div]
    -- From (4n/(9π)) * |cross h (u - m)| / ‖u - m‖² ≤ 2 √Lam,
    -- get ‖u - m‖⁻¹ * |cross h (u - m)| ≤ (9π/(2n)) * √Lam * ‖u - m‖ ≤ (9π/(2n)) * √Lam * dist_hi!
    have h1 : ‖uVert n k_idx - m‖⁻¹ * |cross h (uVert n k_idx - m)| ≤
        (9 * Real.pi / (2 * n)) * Real.sqrt Lam * ‖uVert n k_idx - m‖ := by
      have hmul := mul_le_mul_of_nonneg_left hgap (show 0 ≤ (9 * Real.pi / (4 * n)) * ‖uVert n k_idx - m‖ by positivity)
      have hlhs : (9 * Real.pi / (4 * n)) * ‖uVert n k_idx - m‖ *
          ((4 * (n : ℝ) / (9 * Real.pi)) * |cross h (uVert n k_idx - m)| / ‖uVert n k_idx - m‖ ^ 2) =
          ‖uVert n k_idx - m‖⁻¹ * |cross h (uVert n k_idx - m)| := by
        field_simp [Real.pi_pos.ne', show (n : ℝ) ≠ 0 by positivity, hd_pos.ne']
      have hrhs : (9 * Real.pi / (4 * n)) * ‖uVert n k_idx - m‖ * (2 * Real.sqrt Lam) =
          (9 * Real.pi / (2 * n)) * Real.sqrt Lam * ‖uVert n k_idx - m‖ := by ring
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (hnorm_v.symm ▸ hd_bd.2) (by positivity))
  rw [hv_eq]
  exact ⟨hbd_of h₁ hseg₁ hh₁, hbd_of h₂ hseg₂ hh₂⟩

/-! ## Section 8: Transversality Identity and Regimes R2a, R2b1, R2b2, R3, R4 -/

lemma cross_mul_unit (u a b : ℂ) (hu : ‖u‖ = 1) : cross (u * a) (u * b) = cross a b := by
  unfold cross
  simp only [Complex.mul_re, Complex.mul_im]
  have h1 : u.re * u.re + u.im * u.im = 1 := by
    have := Complex.sq_norm u; rw [hu, Complex.normSq_apply] at this; nlinarith
  linear_combination (a.re * b.im - a.im * b.re) * (h1 - 1)

/-- Exact transversality formula for two rays on the upper semicircle! -/
lemma cross_two_rays_eq (r α₁ α₂ : ℝ) :
    cross (Complex.exp (Complex.I * (α₂ : ℂ)) - (r : ℂ))
          (Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ)) =
      2 * Real.sin ((α₁ - α₂) / 2) *
        ((1 - r) * Real.cos (α₁ / 2) * Real.cos (α₂ / 2) +
         (1 + r) * Real.sin (α₁ / 2) * Real.sin (α₂ / 2)) := by
  have he : ∀ α : ℝ, (Complex.exp (Complex.I * (α : ℂ))).re = Real.cos α ∧
      (Complex.exp (Complex.I * (α : ℂ))).im = Real.sin α := by
    intro α; rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  unfold cross
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    (he α₁).1, (he α₁).2, (he α₂).1, (he α₂).2, sub_zero]
  have ha1 : α₁ = 2 * (α₁ / 2) := by ring
  have ha2 : α₂ = 2 * (α₂ / 2) := by ring
  have hsub : (α₁ - α₂) / 2 = α₁ / 2 - α₂ / 2 := by ring
  rw [hsub, Real.sin_sub]
  conv_lhs => rw [ha1, ha2]
  rw [Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul', Real.cos_two_mul']
  linear_combination 2 * r * Real.sin (α₁ / 2) * Real.cos (α₁ / 2) * Real.sin_sq_add_cos_sq (α₂ / 2) -
    2 * r * Real.sin (α₂ / 2) * Real.cos (α₂ / 2) * Real.sin_sq_add_cos_sq (α₁ / 2)

lemma sin_ge_four_fifths {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    4 / 5 * x ≤ Real.sin x := by
  -- MVT on g(t) = sin t - (4/5) t: g'(t) = cos t - 4/5 ≥ 1 - t²/2 - 4/5 = 1/5 - t²/2 ≥ 3/40 > 0 on [0, 1/2]
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · let g : ℝ → ℝ := fun t => Real.sin t - 4 / 5 * t
    have hderiv : ∀ t : ℝ, HasDerivAt g (Real.cos t - 4 / 5) t := fun t =>
      (Real.hasDerivAt_sin t).sub (by simpa using (hasDerivAt_id t).const_mul (4 / 5 : ℝ))
    rcases exists_hasDerivAt_eq_slope g _ hpos
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => hderiv t) with ⟨c, hc, hslope⟩
    rw [sub_zero, eq_div_iff hpos.ne'] at hslope
    have hg0 : g 0 = 0 := by simp [g]
    have hcos : 4 / 5 ≤ Real.cos c := by
      have := one_sub_cos_le_half_sq c
      nlinarith [hc.1, hc.2]
    have : 0 ≤ g x := by rw [← sub_zero (g x), ← hg0, ← hslope]; nlinarith [hc.1]
    simp only [g] at this; linarith

lemma one_sub_cos_ge_three_tenths_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    3 / 10 * x ^ 2 ≤ 1 - Real.cos x := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul' (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
  rw [h1]
  have hs := sin_ge_four_fifths (by linarith : 0 ≤ x / 2) (by linarith : x / 2 ≤ 1 / 2)
  nlinarith

private lemma cross_unit_rays_eq {r θ_m : ℝ} {m : ℂ}
    (hm : m = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ))) (α₁ α₂ : ℝ) :
    let v₁ := Complex.exp (Complex.I * ((α₁ + θ_m : ℝ) : ℂ)) - m
    let v₂ := Complex.exp (Complex.I * ((α₂ + θ_m : ℝ) : ℂ)) - m
    cross (((1 / ‖v₂‖ : ℝ) : ℂ) * v₂) (((1 / ‖v₁‖ : ℝ) : ℂ) * v₁) =
      cross (Complex.exp (Complex.I * (α₂ : ℂ)) - (r : ℂ))
            (Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ)) /
      (‖Complex.exp (Complex.I * (α₂ : ℂ)) - (r : ℂ)‖ *
       ‖Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ)‖) := by
  intro v₁ v₂
  have hθ_unit : ‖Complex.exp (Complex.I * (θ_m : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hv : ∀ α : ℝ, Complex.exp (Complex.I * ((α + θ_m : ℝ) : ℂ)) - m =
      Complex.exp (Complex.I * (θ_m : ℂ)) * (Complex.exp (Complex.I * (α : ℂ)) - (r : ℂ)) := by
    intro α
    have h1 : Complex.exp (Complex.I * ((α + θ_m : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ_m : ℂ)) * Complex.exp (Complex.I * (α : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hm, mul_sub, ← h1, mul_comm ((r : ℝ) : ℂ)]
  have hnv : ∀ α : ℝ, ‖Complex.exp (Complex.I * ((α + θ_m : ℝ) : ℂ)) - m‖ =
      ‖Complex.exp (Complex.I * (α : ℂ)) - (r : ℂ)‖ := by
    intro α; rw [hv α, norm_mul, hθ_unit, one_mul]
  change cross ((1 / ‖v₂‖) • v₂) ((1 / ‖v₁‖) • v₁) = _
  rw [cross_smul_left, cross_smul_right]
  simp only [v₁, v₂]
  rw [hnv α₂, hnv α₁, hv α₂, hv α₁, cross_mul_unit _ _ _ hθ_unit]; ring

private lemma norm_exp_sub_r_bounds {r : ℝ} (hr0 : 0 < r) (α : ℝ) :
    1 - r ≤ ‖Complex.exp (Complex.I * (α : ℂ)) - (r : ℂ)‖ ∧
    ‖Complex.exp (Complex.I * (α : ℂ)) - (r : ℂ)‖ ≤ 1 + r := by
  have h1 : ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  constructor
  · have := norm_sub_norm_le (Complex.exp (Complex.I * (α : ℂ))) (r : ℂ); linarith
  · have := norm_sub_le (Complex.exp (Complex.I * (α : ℂ))) (r : ℂ); linarith

private lemma le_of_sq_le_sq_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith only [ha, hb, h]

private lemma regime_R2a_D1 {n : ℕ} (hn : 10 ^ 8 ≤ n)
    {r θ_m : ℝ} (hr_lo : 20000 / (n : ℝ) < r) (hR2a : r ≤ 1 / 5)
    (hθ_m : |θ_m| ≤ Real.pi / n)
    {m h₁ h₂ : ℂ} (hm : m = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)))
    (hseg₁' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₁ ∈ uCut n)
    (hseg₂' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₂ ∈ uCut n)
    (hh₁ : ‖h₁‖ ≤ 3 / (n : ℝ)) (hh₂ : ‖h₂‖ ≤ 3 / (n : ℝ)) :
    ∃ α₁ ∈ Icc (Real.pi / 3) (7 * Real.pi / 12),
      let v₁ := Complex.exp (Complex.I * ((α₁ + θ_m : ℝ) : ℂ)) - m
      let e₁ := ((1 / ‖v₁‖ : ℝ) : ℂ) * v₁
      |cross h₁ e₁| ≤ (9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi / n) * (10 * r)) * 2 ∧
      |cross h₂ e₁| ≤ (9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi / n) * (10 * r)) * 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_big : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hr0 : 0 < r := lt_trans (by positivity) hr_lo
  have hr1 : r < 1 := by linarith
  have hres := dsd_interval_width hn hr0 hr1 hθ_m hm hseg₁' hseg₂' hh₁ hh₂ 1 le_rfl 1
      (a_lo := Real.pi / 3) (a_hi := 7 * Real.pi / 12)
      (pp_lo := r / 4) (pp_hi := 10 * r) (dist_lo := 1 / 2) (dist_hi := 2)
      (by rw [div_lt_div_iff₀ hn_pos (by norm_num)]; nlinarith)
      (by linarith)
      (by have : 6 * (2 * Real.pi * 1 / n) ≤ 1 / 1000 := by
            rw [show 6 * (2 * Real.pi * 1 / n) = 12 * Real.pi / n by ring, div_le_iff₀ hn_pos]; nlinarith
          push_cast; linarith)
      (by positivity) (by linarith)
      (by rw [div_le_iff₀ hn_pos]; linarith) (by norm_num)
      (fun α hα => by
        unfold phasePhi''
        have hD_lo : (3 / 5 : ℝ) ≤ 1 - 2 * r * Real.cos α + r ^ 2 := by
          have hc := Real.cos_le_one α; nlinarith only [hr0, hR2a, hc]
        have hD_hi : 1 - 2 * r * Real.cos α + r ^ 2 ≤ 3 / 2 := by
          have hc := Real.neg_one_le_cos α; nlinarith only [hr0, hR2a, hc]
        have hD2_lo : (9 / 25 : ℝ) ≤ (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by nlinarith only [hD_lo]
        have hD2_hi : (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 ≤ 9 / 4 := by nlinarith only [hD_lo, hD_hi]
        have hsin_lo : (3 / 4 : ℝ) ≤ Real.sin α := by
          have hsq3 : (3 / 2 : ℝ) ≤ Real.sqrt 3 :=
            le_of_sq_le_sq_nn (by norm_num) (Real.sqrt_nonneg 3) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
          by_cases hle : α ≤ Real.pi / 2
          · have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hα.1]) hle hα.1
            rw [Real.sin_pi_div_three] at this; linarith
          · rw [← Real.sin_pi_sub α]
            have h2 : Real.pi / 3 ≤ Real.pi - α := by linarith [hα.2]
            have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h2
            rw [Real.sin_pi_div_three] at this; linarith
        have hsin_hi : Real.sin α ≤ 1 := Real.sin_le_one α
        have h1r2_lo : (24 / 25 : ℝ) ≤ 1 - r ^ 2 := by nlinarith only [hr0, hR2a]
        have h1r2_hi : 1 - r ^ 2 ≤ 1 := by nlinarith only [hr0]
        have hnum_lo : 36 / 25 * r ≤ 2 * r * (1 - r ^ 2) * Real.sin α := by
          have h1 : 48 / 25 * r ≤ 2 * r * (1 - r ^ 2) := by nlinarith only [hr0, h1r2_lo]
          nlinarith only [hr0, h1, hsin_lo]
        have hnum_hi : 2 * r * (1 - r ^ 2) * Real.sin α ≤ 2 * r := by
          have h1 : 2 * r * (1 - r ^ 2) ≤ 2 * r := by nlinarith only [hr0, h1r2_hi]
          nlinarith only [hr0, h1, hsin_hi, hsin_lo]
        have hneg : -(-2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2) =
            2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by ring
        rw [hneg]; constructor
        · rw [le_div_iff₀ (by positivity)]; nlinarith only [hr0, hD2_hi, hnum_lo]
        · rw [div_le_iff₀ (by positivity)]; nlinarith only [hr0, hD2_lo, hnum_hi])
      (fun α _ => ⟨by linarith [(norm_exp_sub_r_bounds hr0 α).1], by linarith [(norm_exp_sub_r_bounds hr0 α).2]⟩)
      (by
        push_cast
        have : (2 * Real.pi * (1 : ℝ) ^ 2 / n) * (10 * r) = (20 * Real.pi * r) / n := by ring
        rw [this, div_lt_iff₀ hn_pos]; nlinarith only [hn_big, hpi_hi, hR2a, hr0])
      (by
        push_cast; unfold phasePhi'
        have hcos : (2 / 5 : ℝ) ≤ Real.cos (Real.pi / 3 + 2 * (2 * Real.pi * 1 / n)) := by
          have hlip := Real.abs_cos_sub_cos_le (Real.pi / 3 + 2 * (2 * Real.pi * 1 / n)) (Real.pi / 3)
          rw [Real.cos_pi_div_three] at hlip
          have hstep : |Real.pi / 3 + 2 * (2 * Real.pi * 1 / n) - Real.pi / 3| ≤ 1 / 10 := by
            rw [add_sub_cancel_left, abs_of_pos (by positivity),
              show 2 * (2 * Real.pi * 1 / n) = 4 * Real.pi / n by ring, div_le_iff₀ hn_pos]
            nlinarith only [hn_big, hpi_hi]
          linarith [(abs_le.mp (hlip.trans hstep)).1]
        have hden := denom_pos hr0.le hr1 (Real.pi / 3 + 2 * (2 * Real.pi * 1 / n))
        have h1 : (1 : ℝ) ≤ (1 - r ^ 2) / (1 - 2 * r * Real.cos (Real.pi / 3 + 2 * (2 * Real.pi * 1 / n)) + r ^ 2) := by
          rw [one_le_div hden]; nlinarith only [hr0, hR2a, hcos]
        linarith [Real.sqrt_nonneg ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * (10 * r))])
      (by
        push_cast; unfold phasePhi'
        have hsin12 : (1 / 4 : ℝ) ≤ Real.sin (Real.pi / 12) := by
          have h1 : 1 - 2 * Real.sin (Real.pi / 12) ^ 2 = Real.cos (Real.pi / 6) := by
            rw [show Real.pi / 6 = 2 * (Real.pi / 12) by ring, Real.cos_two_mul']
            linarith [Real.sin_sq_add_cos_sq (Real.pi / 12)]
          rw [Real.cos_pi_div_six] at h1
          have hsq3 : Real.sqrt 3 ≤ 1.74 :=
            le_of_sq_le_sq_nn (Real.sqrt_nonneg 3) (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
          have hsin_nn : 0 ≤ Real.sin (Real.pi / 12) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
          exact le_of_sq_le_sq_nn (by norm_num) hsin_nn (by linarith)
        have hcos7 : Real.cos (7 * Real.pi / 12) ≤ -(1 / 4) := by
          have : Real.cos (7 * Real.pi / 12) = -Real.sin (Real.pi / 12) := by
            rw [show 7 * Real.pi / 12 = Real.pi / 12 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
          linarith
        have hcos_hi : Real.cos (7 * Real.pi / 12 - 3 * (2 * Real.pi * 1 / n)) ≤ -(1 / 5) := by
          have hlip := Real.abs_cos_sub_cos_le (7 * Real.pi / 12 - 3 * (2 * Real.pi * 1 / n)) (7 * Real.pi / 12)
          have hstep : |7 * Real.pi / 12 - 3 * (2 * Real.pi * 1 / n) - 7 * Real.pi / 12| ≤ 1 / 20 := by
            rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity),
              show 3 * (2 * Real.pi * 1 / n) = 6 * Real.pi / n by ring, div_le_iff₀ hn_pos]
            nlinarith only [hn_big, hpi_hi]
          linarith [(abs_le.mp (hlip.trans hstep)).2]
        have hden := denom_pos hr0.le hr1 (7 * Real.pi / 12 - 3 * (2 * Real.pi * 1 / n))
        have hfp_le : (1 - r ^ 2) / (1 - 2 * r * Real.cos (7 * Real.pi / 12 - 3 * (2 * Real.pi * 1 / n)) + r ^ 2) ≤
            1 - 3 / 10 * r := by
          rw [div_le_iff₀ hden]
          have hcos_mul : 2 * r * (1 / 5) ≤ -2 * r * Real.cos (7 * Real.pi / 12 - 3 * (2 * Real.pi * 1 / n)) := by
            nlinarith only [hr0, hcos_hi]
          nlinarith only [hr0, hR2a, hcos_mul]
        have h4sq : 4 * Real.sqrt ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * (10 * r)) ≤ 3 / 10 * r := by
          have hsq : (4 * Real.sqrt ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * (10 * r))) ^ 2 ≤ (3 / 10 * r) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            have h320 : 320 * Real.pi / n ≤ 9 / 100 * r := by
              have h1 : 320 * Real.pi ≤ 1800 := by linarith
              have h2 : 1800 / (n : ℝ) = 9 / 100 * (20000 / (n : ℝ)) := by ring
              have h3 := div_le_div_of_nonneg_right h1 hn_pos.le
              linarith
            have hl : (4 : ℝ) ^ 2 * (2 * Real.pi * 1 ^ 2 / n * (10 * r)) = (320 * Real.pi / n) * r := by ring
            rw [hl]; nlinarith only [hr0, h320]
          exact le_of_sq_le_sq_nn (by positivity) (by positivity) hsq
        linarith)
  simpa using hres

private lemma regime_R2a_le {n : ℕ} (hn : 10 ^ 8 ≤ n)
    {r θ_m : ℝ} (hr_lo : 20000 / (n : ℝ) < r) (hR2a : r ≤ 1 / 5)
    (hθ_m : |θ_m| ≤ Real.pi / n)
    {m h₁ h₂ : ℂ} (hm : m = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)))
    (hseg₁' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₁ ∈ uCut n)
    (hseg₂' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₂ ∈ uCut n)
    (hh₁ : ‖h₁‖ ≤ 3 / (n : ℝ)) (hh₂ : ‖h₂‖ ≤ 3 / (n : ℝ)) :
    2304 * |cross h₁ h₂| ≤ 10 ^ 14 / (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_big : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hr0 : 0 < r := lt_trans (by positivity) hr_lo
  have hr1 : r < 1 := by linarith
  have hD1 := regime_R2a_D1 hn hr_lo hR2a hθ_m hm hseg₁' hseg₂' hh₁ hh₂
  let q : ℕ := Nat.ceil (1 / (7 / 5 * r))
  have hq_lo : 1 / (7 / 5 * r) ≤ (q : ℝ) := Nat.le_ceil _
  have hq_hi : (q : ℝ) < 1 / (7 / 5 * r) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hq_ge4 : 4 ≤ q := by
    have : (3 : ℝ) < 1 / (7 / 5 * r) := by rw [lt_div_iff₀ (by positivity)]; linarith
    have : (3 : ℝ) < (q : ℝ) := lt_of_lt_of_le this hq_lo
    exact_mod_cast (show 3 < q by exact_mod_cast this)
  have hq_le_inv : (q : ℝ) ≤ 1 / r := by
    have h1 : 1 / (7 / 5 * r) + 1 ≤ 1 / r := by
      rw [div_add_one (by positivity), div_le_div_iff₀ (by positivity) hr0]; nlinarith
    linarith
  have hq_ge_inv : 5 / (7 * r) ≤ (q : ℝ) := by
    have : 5 / (7 * r) = 1 / (7 / 5 * r) := by ring
    linarith
  have hD2 : ∃ α₂ ∈ Icc (5 * Real.pi / 8) (11 * Real.pi / 12),
      let v₂ := Complex.exp (Complex.I * ((α₂ + θ_m : ℝ) : ℂ)) - m
      let e₂ := ((1 / ‖v₂‖ : ℝ) : ℂ) * v₂
      |cross h₁ e₂| ≤ (9 * Real.pi / (2 * n)) *
        Real.sqrt ((2 * Real.pi * (q : ℝ) ^ 2 / n) * (2 * r)) * 2 ∧
      |cross h₂ e₂| ≤ (9 * Real.pi / (2 * n)) *
        Real.sqrt ((2 * Real.pi * (q : ℝ) ^ 2 / n) * (2 * r)) * 2 := by
    have hqR_pos : (0 : ℝ) < q := by positivity
    have hqstep : 2 * Real.pi * (q : ℝ) / n ≤ 1 / 3000 := by
      calc 2 * Real.pi * (q : ℝ) / n ≤ 2 * Real.pi * (1 / r) / n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le_inv (by positivity)) hn_pos.le
        _ = 2 * Real.pi / (r * n) := by ring
        _ ≤ 2 * Real.pi / 20000 := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            have := (div_lt_iff₀ hn_pos).mp hr_lo; linarith
        _ ≤ 1 / 3000 := by linarith
    have hLam_bd : (2 * Real.pi * (q : ℝ) ^ 2 / n) * (2 * r) ≤ 4 * Real.pi / 20000 := by
      have h1 : (q : ℝ) ^ 2 * r ≤ 1 / r := by
        have : (q : ℝ) ^ 2 ≤ (1 / r) ^ 2 := sq_le_sq' (by linarith) hq_le_inv
        calc (q : ℝ) ^ 2 * r ≤ (1 / r) ^ 2 * r := mul_le_mul_of_nonneg_right this hr0.le
          _ = 1 / r := by field_simp [hr0.ne']
      calc (2 * Real.pi * (q : ℝ) ^ 2 / n) * (2 * r)
          = (4 * Real.pi / n) * ((q : ℝ) ^ 2 * r) := by ring
        _ ≤ (4 * Real.pi / n) * (1 / r) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * Real.pi / (r * n) := by ring
        _ ≤ 4 * Real.pi / 20000 := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            have := (div_lt_iff₀ hn_pos).mp hr_lo; linarith
    have hres := dsd_interval_width hn hr0 hr1 hθ_m hm hseg₁' hseg₂' hh₁ hh₂ q (by omega) ((q : ℤ) - 1)
      (a_lo := 5 * Real.pi / 8) (a_hi := 11 * Real.pi / 12)
      (pp_lo := r / 16) (pp_hi := 2 * r) (dist_lo := 1 / 2) (dist_hi := 2)
      (by rw [div_lt_div_iff₀ hn_pos (by norm_num)]; nlinarith)
      (by linarith) (by linarith) (by positivity) (by linarith)
      (by rw [div_le_iff₀ hn_pos]; linarith) (by norm_num)
      (fun α hα => by
        unfold phasePhi''
        have hcos_le0 : Real.cos α ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hα.1]) (by linarith [hα.2])
        have hD_lo : (1 : ℝ) ≤ 1 - 2 * r * Real.cos α + r ^ 2 := by nlinarith only [hr0, hcos_le0]
        have hD_hi : 1 - 2 * r * Real.cos α + r ^ 2 ≤ 3 / 2 := by
          have hc := Real.neg_one_le_cos α; nlinarith only [hr0, hR2a, hc]
        have hD2_lo : (1 : ℝ) ≤ (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by nlinarith only [hD_lo]
        have hD2_hi : (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 ≤ 9 / 4 := by nlinarith only [hD_lo, hD_hi]
        have hsin_lo : (1 / 8 : ℝ) ≤ Real.sin α := by
          rw [← Real.sin_pi_sub α]
          linarith [sin_ge_half_mul (by linarith [hα.2] : 0 ≤ Real.pi - α) (by linarith [hα.1]), hα.2]
        have hsin_hi : Real.sin α ≤ 1 := Real.sin_le_one α
        have h1r2_lo : (24 / 25 : ℝ) ≤ 1 - r ^ 2 := by nlinarith only [hr0, hR2a]
        have h1r2_hi : 1 - r ^ 2 ≤ 1 := by nlinarith only [hr0]
        have hnum_lo : 6 / 25 * r ≤ 2 * r * (1 - r ^ 2) * Real.sin α := by
          have h1 : 48 / 25 * r ≤ 2 * r * (1 - r ^ 2) := by nlinarith only [hr0, h1r2_lo]
          nlinarith only [hr0, h1, hsin_lo]
        have hnum_hi : 2 * r * (1 - r ^ 2) * Real.sin α ≤ 2 * r := by
          have h1 : 2 * r * (1 - r ^ 2) ≤ 2 * r := by nlinarith only [hr0, h1r2_hi]
          nlinarith only [hr0, h1, hsin_hi, hsin_lo]
        have hneg : -(-2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2) =
            2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by ring
        rw [hneg]; constructor
        · rw [le_div_iff₀ (by positivity)]; nlinarith only [hr0, hD2_hi, hnum_lo]
        · rw [div_le_iff₀ (by positivity)]; nlinarith only [hr0, hD2_lo, hnum_hi])
      (fun α _ => ⟨by linarith [(norm_exp_sub_r_bounds hr0 α).1], by linarith [(norm_exp_sub_r_bounds hr0 α).2]⟩)
      (by linarith)
      (by
        push_cast; unfold phasePhi'
        have hcos_ge : -(2 / 5 : ℝ) ≤ Real.cos (5 * Real.pi / 8 + 2 * (2 * Real.pi * (q : ℝ) / n)) := by
          have h58 : Real.cos (5 * Real.pi / 8) = -Real.sin (Real.pi / 8) := by
            rw [show 5 * Real.pi / 8 = Real.pi / 8 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
          have hsin8 : Real.sin (Real.pi / 8) ≤ Real.pi / 8 := Real.sin_le (by positivity)
          have hlip := Real.abs_cos_sub_cos_le (5 * Real.pi / 8 + 2 * (2 * Real.pi * (q : ℝ) / n)) (5 * Real.pi / 8)
          have hdiff : |5 * Real.pi / 8 + 2 * (2 * Real.pi * (q : ℝ) / n) - 5 * Real.pi / 8| ≤ 1 / 1000 := by
            rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith
          linarith [(abs_le.mp (hlip.trans hdiff)).1]
        have hden := denom_pos hr0.le hr1 (5 * Real.pi / 8 + 2 * (2 * Real.pi * (q : ℝ) / n))
        have hfp_ge : 1 - r ≤ (1 - r ^ 2) / (1 - 2 * r * Real.cos (5 * Real.pi / 8 + 2 * (2 * Real.pi * (q : ℝ) / n)) + r ^ 2) := by
          rw [le_div_iff₀ hden]
          have hc : -(4 / 5 : ℝ) * r ≤ 2 * r * Real.cos (5 * Real.pi / 8 + 2 * (2 * Real.pi * (q : ℝ) / n)) := by
            nlinarith only [hr0, hcos_ge]
          have h1r : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
          rw [h1r]
          exact mul_le_mul_of_nonneg_left (by nlinarith only [hr0, hR2a, hc]) (by linarith)
        have hqr : (q : ℝ) * r ≤ 1 := by rwa [le_div_iff₀ hr0] at hq_le_inv
        have hsq_nn := Real.sqrt_nonneg ((2 * Real.pi * (q : ℝ) ^ 2 / n) * (2 * r))
        nlinarith only [hqR_pos, hfp_ge, hqr, hsq_nn])
      (by
        push_cast; unfold phasePhi'
        have hcos11 : Real.cos (11 * Real.pi / 12) ≤ -(96 / 100) := by
          have : Real.cos (11 * Real.pi / 12) = -Real.cos (Real.pi / 12) := by
            rw [show 11 * Real.pi / 12 = Real.pi - Real.pi / 12 by ring, Real.cos_pi_sub]
          have h1 := one_sub_cos_le_half_sq (Real.pi / 12)
          nlinarith only [this, h1, hpi_hi, Real.pi_pos]
        have hcos_hi : Real.cos (11 * Real.pi / 12 - 3 * (2 * Real.pi * (q : ℝ) / n)) ≤ -(95 / 100) := by
          have hlip := Real.abs_cos_sub_cos_le (11 * Real.pi / 12 - 3 * (2 * Real.pi * (q : ℝ) / n)) (11 * Real.pi / 12)
          have hdiff : |11 * Real.pi / 12 - 3 * (2 * Real.pi * (q : ℝ) / n) - 11 * Real.pi / 12| ≤ 1 / 500 := by
            rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith
          linarith [(abs_le.mp (hlip.trans hdiff)).2]
        have hden := denom_pos hr0.le hr1 (11 * Real.pi / 12 - 3 * (2 * Real.pi * (q : ℝ) / n))
        have hfp_le : (1 - r ^ 2) / (1 - 2 * r * Real.cos (11 * Real.pi / 12 - 3 * (2 * Real.pi * (q : ℝ) / n)) + r ^ 2) ≤
            1 - 16 / 10 * r := by
          rw [div_le_iff₀ hden]
          have hc : 19 / 10 * r ≤ -2 * r * Real.cos (11 * Real.pi / 12 - 3 * (2 * Real.pi * (q : ℝ) / n)) := by
            nlinarith only [hr0, hcos_hi]
          nlinarith only [hr0, hR2a, hc]
        have hqr_ge : (5 / 7 : ℝ) ≤ (q : ℝ) * r := by
          have := mul_le_mul_of_nonneg_right hq_ge_inv hr0.le
          have h1 : 5 / (7 * r) * r = 5 / 7 := by field_simp [hr0.ne']
          linarith
        have h4sq : 4 * Real.sqrt ((2 * Real.pi * (q : ℝ) ^ 2 / n) * (2 * r)) ≤ 11 / 100 := by
          have hsq : (4 * Real.sqrt ((2 * Real.pi * (q : ℝ) ^ 2 / n) * (2 * r))) ^ 2 ≤ (11 / 100 : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
          exact le_of_sq_le_sq_nn (by positivity) (by norm_num) hsq
        nlinarith only [hqR_pos, hfp_le, hqr_ge, h4sq])
    simpa using hres
  rcases hD1 with ⟨α₁, hα₁, hw₁⟩
  rcases hD2 with ⟨α₂, hα₂, hw₂⟩
  let v₁ := Complex.exp (Complex.I * ((α₁ + θ_m : ℝ) : ℂ)) - m
  let v₂ := Complex.exp (Complex.I * ((α₂ + θ_m : ℝ) : ℂ)) - m
  let e₁ := ((1 / ‖v₁‖ : ℝ) : ℂ) * v₁
  let e₂ := ((1 / ‖v₂‖ : ℝ) : ℂ) * v₂
  have hdet : (1 / 1000 : ℝ) ≤ |cross e₁ e₂| := by
    rw [cross_unit_rays_eq hm α₂ α₁, cross_two_rays_eq r α₂ α₁]
    have hgap : Real.pi / 24 ≤ α₂ - α₁ := by linarith [hα₁.2, hα₂.1]
    have hsin_gap : Real.pi / 96 ≤ Real.sin ((α₂ - α₁) / 2) := by
      linarith [sin_ge_half_mul (by linarith : 0 ≤ (α₂ - α₁) / 2) (by linarith [hα₁.1, hα₂.2])]
    have hsin1 : (1 / 4 : ℝ) ≤ Real.sin (α₁ / 2) := by
      linarith [sin_ge_half_mul (by linarith [hα₁.1] : 0 ≤ α₁ / 2) (by linarith [hα₁.2]), hα₁.1]
    have hsin2 : (1 / 4 : ℝ) ≤ Real.sin (α₂ / 2) := by
      linarith [sin_ge_half_mul (by linarith [hα₂.1] : 0 ≤ α₂ / 2) (by linarith [hα₂.2]), hα₂.1]
    have hcos1_nn : 0 ≤ Real.cos (α₁ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα₁.1], by linarith [hα₁.2]⟩
    have hcos2_nn : 0 ≤ Real.cos (α₂ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα₂.1], by linarith [hα₂.2]⟩
    have hnum : (4 / 1000 : ℝ) ≤ 2 * Real.sin ((α₂ - α₁) / 2) *
        ((1 - r) * Real.cos (α₂ / 2) * Real.cos (α₁ / 2) + (1 + r) * Real.sin (α₂ / 2) * Real.sin (α₁ / 2)) := by
      have h1a : (1 / 4 : ℝ) ≤ (1 + r) * Real.sin (α₂ / 2) := by nlinarith only [hr0, hsin2]
      have h1 : (1 / 16 : ℝ) ≤ (1 + r) * Real.sin (α₂ / 2) * Real.sin (α₁ / 2) := by nlinarith only [h1a, hsin1]
      have h2 : 0 ≤ (1 - r) * Real.cos (α₂ / 2) * Real.cos (α₁ / 2) := by positivity
      nlinarith only [hsin_gap, hpi_lo, h1, h2]
    have hden_pos : 0 < ‖Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ)‖ *
        ‖Complex.exp (Complex.I * (α₂ : ℂ)) - (r : ℂ)‖ :=
      mul_pos (by linarith [(norm_exp_sub_r_bounds hr0 α₁).1]) (by linarith [(norm_exp_sub_r_bounds hr0 α₂).1])
    have hden_le : ‖Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ)‖ *
        ‖Complex.exp (Complex.I * (α₂ : ℂ)) - (r : ℂ)‖ ≤ 4 := by
      have h1 := (norm_exp_sub_r_bounds hr0 α₁).2
      have h2 := (norm_exp_sub_r_bounds hr0 α₂).2
      have h1_nn := norm_nonneg (Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ))
      have h2_nn := norm_nonneg (Complex.exp (Complex.I * (α₂ : ℂ)) - (r : ℂ))
      nlinarith only [h1, h2, h1_nn, h2_nn, hr1]
    have hnum_pos : 0 < 2 * Real.sin ((α₂ - α₁) / 2) *
        ((1 - r) * Real.cos (α₂ / 2) * Real.cos (α₁ / 2) + (1 + r) * Real.sin (α₂ / 2) * Real.sin (α₁ / 2)) :=
      lt_of_lt_of_le (by norm_num) hnum
    rw [abs_of_pos (div_pos hnum_pos hden_pos)]
    calc (1 / 1000 : ℝ) = (4 / 1000) / 4 := by norm_num
      _ ≤ _ := div_le_div₀ hnum_pos.le hnum hden_pos hden_le
  refine (area_le_of_two_dirs (by norm_num : (0 : ℝ) < 1 / 1000) hdet hw₁ hw₂).trans ?_
  have hsq_prod : Real.sqrt ((2 * Real.pi / n) * (10 * r)) *
      Real.sqrt ((2 * Real.pi * (q : ℝ) ^ 2 / n) * (2 * r)) ≤ 20 * Real.pi / n := by
    rw [← Real.sqrt_mul (by positivity)]
    have hinside : (2 * Real.pi / n) * (10 * r) * ((2 * Real.pi * (q : ℝ) ^ 2 / n) * (2 * r)) ≤
        (20 * Real.pi / n) ^ 2 := by
      have hqr : (q : ℝ) * r ≤ 1 := by rwa [le_div_iff₀ hr0] at hq_le_inv
      have hqr_nn : 0 ≤ (q : ℝ) * r := by positivity
      have hqr2 : ((q : ℝ) * r) ^ 2 ≤ 1 := by nlinarith only [hqr, hqr_nn]
      have hl : (2 * Real.pi / n) * (10 * r) * ((2 * Real.pi * (q : ℝ) ^ 2 / n) * (2 * r)) =
          (80 * Real.pi ^ 2 / (n : ℝ) ^ 2) * ((q : ℝ) * r) ^ 2 := by ring
      have hr' : (20 * Real.pi / (n : ℝ)) ^ 2 = 400 * (Real.pi ^ 2 / (n : ℝ) ^ 2) := by ring
      have hhl : (80 * Real.pi ^ 2 / (n : ℝ) ^ 2) = 80 * (Real.pi ^ 2 / (n : ℝ) ^ 2) := by ring
      have hpos : 0 ≤ Real.pi ^ 2 / (n : ℝ) ^ 2 := by positivity
      rw [hl, hhl, hr']; nlinarith only [hqr2, hpos]
    exact (Real.sqrt_le_sqrt hinside).trans (le_of_eq (Real.sqrt_sq (by positivity)))
  have heq : 4608 * ((9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi / n) * (10 * r)) * 2) *
      ((9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi * (q : ℝ) ^ 2 / n) * (2 * r)) * 2) / (1 / 1000) =
      (4608 * 1000 * 81 * Real.pi ^ 2 / (n : ℝ) ^ 2) *
        (Real.sqrt ((2 * Real.pi / n) * (10 * r)) *
         Real.sqrt ((2 * Real.pi * (q : ℝ) ^ 2 / n) * (2 * r))) := by ring
  rw [heq]
  calc _ ≤ (4608 * 1000 * 81 * Real.pi ^ 2 / (n : ℝ) ^ 2) * (20 * Real.pi / n) :=
        mul_le_mul_of_nonneg_left hsq_prod (by positivity)
    _ = (4608 * 1000 * 81 * 20 * Real.pi ^ 3) / (n : ℝ) ^ 3 := by ring
    _ ≤ 10 ^ 14 / (n : ℝ) ^ 3 := div_le_div_of_nonneg_right
        (by have hpi3 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 3; linarith) (by positivity)
private lemma regime_R2b1_D1 {n : ℕ} (hn : 10 ^ 8 ≤ n)
    {r θ_m : ℝ} (hr_lo : 1 / 5 < r) (hR2b1 : r ≤ 1 / 3)
    (hθ_m : |θ_m| ≤ Real.pi / n)
    {m h₁ h₂ : ℂ} (hm : m = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)))
    (hseg₁' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₁ ∈ uCut n)
    (hseg₂' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₂ ∈ uCut n)
    (hh₁ : ‖h₁‖ ≤ 3 / (n : ℝ)) (hh₂ : ‖h₂‖ ≤ 3 / (n : ℝ)) :
    ∃ α₁ ∈ Icc (11 / 10 : ℝ) (9 / 5),
      let v₁ := Complex.exp (Complex.I * ((α₁ + θ_m : ℝ) : ℂ)) - m
      let e₁ := ((1 / ‖v₁‖ : ℝ) : ℂ) * v₁
      |cross h₁ e₁| ≤ (9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi / n) * 40) * 2 ∧
      |cross h₂ e₁| ≤ (9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi / n) * 40) * 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_big : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hres := dsd_interval_width hn hr0 hr1 hθ_m hm hseg₁' hseg₂' hh₁ hh₂ 1 le_rfl 1
      (a_lo := 11 / 10) (a_hi := 9 / 5) (pp_lo := 1 / 100) (pp_hi := 40)
      (dist_lo := 1 / 2) (dist_hi := 2)
      (by rw [div_lt_iff₀ hn_pos]; nlinarith) (by linarith)
      (by have : 6 * (2 * Real.pi * 1 / n) ≤ 1 / 1000 := by
            rw [show 6 * (2 * Real.pi * 1 / n) = 12 * Real.pi / n by ring, div_le_iff₀ hn_pos]; nlinarith
          push_cast; linarith)
      (by norm_num) (by norm_num) (by rw [div_le_iff₀ hn_pos]; linarith) (by norm_num)
      (fun α hα => by
        unfold phasePhi''
        have hD_lo : (4 / 9 : ℝ) ≤ 1 - 2 * r * Real.cos α + r ^ 2 := by
          have := Real.cos_le_one α; nlinarith
        have hD_hi : 1 - 2 * r * Real.cos α + r ^ 2 ≤ 16 / 9 := by
          have := Real.neg_one_le_cos α; nlinarith
        have hD2_lo : (16 / 81 : ℝ) ≤ (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by nlinarith
        have hD2_hi : (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 ≤ 256 / 81 := by nlinarith
        have hsin_lo : (1 / 4 : ℝ) ≤ Real.sin α := by
          by_cases hle : α ≤ Real.pi / 2
          · linarith [sin_ge_half_mul (by linarith [hα.1]) hle, hα.1]
          · rw [← Real.sin_pi_sub α]
            linarith [sin_ge_half_mul (by linarith [hα.2] : 0 ≤ Real.pi - α) (by linarith), hα.2]
        have hsin_hi : Real.sin α ≤ 1 := Real.sin_le_one α
        have h1r2_lo : (8 / 9 : ℝ) ≤ 1 - r ^ 2 := by nlinarith
        have h1r2_hi : 1 - r ^ 2 ≤ 1 := by nlinarith
        have hnum_lo : (4 / 45 : ℝ) ≤ 2 * r * (1 - r ^ 2) * Real.sin α := by
          have : (16 / 45 : ℝ) ≤ 2 * r * (1 - r ^ 2) := by nlinarith
          nlinarith
        have hnum_hi : 2 * r * (1 - r ^ 2) * Real.sin α ≤ 2 / 3 := by
          have : 2 * r * (1 - r ^ 2) ≤ 2 / 3 := by nlinarith
          nlinarith
        have hneg : -(-2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2) =
            2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by ring
        rw [hneg]; constructor
        · rw [le_div_iff₀ (by positivity)]; linarith
        · rw [div_le_iff₀ (by positivity)]; linarith)
      (fun α _ => ⟨by linarith [(norm_exp_sub_r_bounds hr0 α).1], by linarith [(norm_exp_sub_r_bounds hr0 α).2]⟩)
      (by push_cast; rw [show (2 * Real.pi * (1 : ℝ) ^ 2 / n) * 40 = 80 * Real.pi / n by ring, div_lt_iff₀ hn_pos]; nlinarith)
      (by
        push_cast; unfold phasePhi'
        have harg_le : 11 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n) ≤ 111 / 100 := by
          have : 2 * (2 * Real.pi * (1 : ℝ) / n) ≤ 1 / 100 := by
            rw [show 2 * (2 * Real.pi * (1 : ℝ) / n) = 4 * Real.pi / n by ring, div_le_iff₀ hn_pos]
            nlinarith only [hn_big, hpi_hi]
          linarith
        have hcos : (38 / 100 : ℝ) ≤ Real.cos (11 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n)) := by
          have h1 := one_sub_cos_le_half_sq (11 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n))
          have hsq : (11 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n)) ^ 2 ≤ (111 / 100 : ℝ) ^ 2 :=
            sq_le_sq' (by linarith [show (0 : ℝ) ≤ 2 * (2 * Real.pi * (1 : ℝ) / n) by positivity]) harg_le
          linarith
        have hden := denom_pos hr0.le hr1 (11 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n))
        have h1 : (1 : ℝ) ≤ (1 - r ^ 2) / (1 - 2 * r * Real.cos (11 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n)) + r ^ 2) := by
          rw [one_le_div hden]
          have hc : 76 / 100 * r ≤ 2 * r * Real.cos (11 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n)) := by
            nlinarith only [hr0, hcos]
          nlinarith only [hr0, hR2b1, hc]
        linarith [Real.sqrt_nonneg ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * 40)])
      (by
        push_cast; unfold phasePhi'
        have harg_ge : (179 / 100 : ℝ) ≤ 9 / 5 - 3 * (2 * Real.pi * (1 : ℝ) / n) := by
          have : 3 * (2 * Real.pi * (1 : ℝ) / n) ≤ 1 / 100 := by
            rw [show 3 * (2 * Real.pi * (1 : ℝ) / n) = 6 * Real.pi / n by ring, div_le_iff₀ hn_pos]
            nlinarith only [hn_big, hpi_hi]
          linarith
        have hcos : Real.cos (9 / 5 - 3 * (2 * Real.pi * (1 : ℝ) / n)) ≤ -(1 / 10) := by
          have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num)
            (by linarith [show (0 : ℝ) < 3 * (2 * Real.pi * (1 : ℝ) / n) by positivity]) harg_ge
          have h2 : Real.cos (179 / 100) = -Real.sin (179 / 100 - Real.pi / 2) := by
            conv_lhs => rw [show (179 / 100 : ℝ) = (179 / 100 - Real.pi / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
          have h3 := sin_ge_half_mul (by linarith : 0 ≤ (179 / 100 : ℝ) - Real.pi / 2) (by linarith)
          linarith
        have hden := denom_pos hr0.le hr1 (9 / 5 - 3 * (2 * Real.pi * (1 : ℝ) / n))
        have hfp : (1 - r ^ 2) / (1 - 2 * r * Real.cos (9 / 5 - 3 * (2 * Real.pi * (1 : ℝ) / n)) + r ^ 2) ≤ 98 / 100 := by
          rw [div_le_iff₀ hden]
          have hc : 2 / 10 * r ≤ -2 * r * Real.cos (9 / 5 - 3 * (2 * Real.pi * (1 : ℝ) / n)) := by
            nlinarith only [hr0, hcos]
          nlinarith only [hr0, hr_lo, hR2b1, hc]
        have h4sq : 4 * Real.sqrt ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * 40) ≤ 2 / 100 := by
          have hsq : (4 * Real.sqrt ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * 40)) ^ 2 ≤ (2 / 100 : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity),
              show (4 : ℝ) ^ 2 * (2 * Real.pi * 1 ^ 2 / n * 40) = 1280 * Real.pi / n by ring,
              div_le_iff₀ hn_pos]; nlinarith only [hn_big, hpi_hi]
          exact le_of_sq_le_sq_nn (by positivity) (by norm_num) hsq
        linarith)
  simpa using hres

private lemma regime_R2b1_le {n : ℕ} (hn : 10 ^ 8 ≤ n)
    {r θ_m : ℝ} (hr_lo : 1 / 5 < r) (hR2b1 : r ≤ 1 / 3)
    (hθ_m : |θ_m| ≤ Real.pi / n)
    {m h₁ h₂ : ℂ} (hm : m = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)))
    (hseg₁' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₁ ∈ uCut n)
    (hseg₂' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₂ ∈ uCut n)
    (hh₁ : ‖h₁‖ ≤ 3 / (n : ℝ)) (hh₂ : ‖h₂‖ ≤ 3 / (n : ℝ)) :
    2304 * |cross h₁ h₂| ≤ 10 ^ 14 / (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_big : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hD1 := regime_R2b1_D1 hn hr_lo hR2b1 hθ_m hm hseg₁' hseg₂' hh₁ hh₂
  have hD2 : ∃ α₂ ∈ Icc (1 / 10 : ℝ) (106 / 100),
      let v₂ := Complex.exp (Complex.I * ((α₂ + θ_m : ℝ) : ℂ)) - m
      let e₂ := ((1 / ‖v₂‖ : ℝ) : ℂ) * v₂
      |cross h₁ e₂| ≤ (9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi * 9 / n) * 40) * 2 ∧
      |cross h₂ e₂| ≤ (9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi * 9 / n) * 40) * 2 := by
    have hres := dsd_interval_width hn hr0 hr1 hθ_m hm hseg₁' hseg₂' hh₁ hh₂ 3 (by norm_num) 4
      (a_lo := 1 / 10) (a_hi := 106 / 100) (pp_lo := 1 / 1000) (pp_hi := 40)
      (dist_lo := 1 / 2) (dist_hi := 2)
      (by rw [div_lt_iff₀ hn_pos]; nlinarith) (by linarith)
      (by have : 6 * (2 * Real.pi * 3 / n) ≤ 1 / 1000 := by
            rw [show 6 * (2 * Real.pi * 3 / n) = 36 * Real.pi / n by ring, div_le_iff₀ hn_pos]; nlinarith
          push_cast; linarith)
      (by norm_num) (by norm_num) (by rw [div_le_iff₀ hn_pos]; linarith) (by norm_num)
      (fun α hα => by
        unfold phasePhi''
        have hD_lo : (4 / 9 : ℝ) ≤ 1 - 2 * r * Real.cos α + r ^ 2 := by
          have := Real.cos_le_one α; nlinarith
        have hD_hi : 1 - 2 * r * Real.cos α + r ^ 2 ≤ 16 / 9 := by
          have := Real.neg_one_le_cos α; nlinarith
        have hD2_lo : (16 / 81 : ℝ) ≤ (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by nlinarith
        have hD2_hi : (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 ≤ 256 / 81 := by nlinarith
        have hsin_lo : (1 / 20 : ℝ) ≤ Real.sin α := by
          linarith [sin_ge_half_mul (by linarith [hα.1]) (by linarith [hα.2] : α ≤ Real.pi / 2), hα.1]
        have hsin_hi : Real.sin α ≤ 1 := Real.sin_le_one α
        have h1r2_lo : (8 / 9 : ℝ) ≤ 1 - r ^ 2 := by nlinarith
        have h1r2_hi : 1 - r ^ 2 ≤ 1 := by nlinarith
        have hnum_lo : (4 / 225 : ℝ) ≤ 2 * r * (1 - r ^ 2) * Real.sin α := by
          have : (16 / 45 : ℝ) ≤ 2 * r * (1 - r ^ 2) := by nlinarith
          nlinarith
        have hnum_hi : 2 * r * (1 - r ^ 2) * Real.sin α ≤ 2 / 3 := by
          have : 2 * r * (1 - r ^ 2) ≤ 2 / 3 := by nlinarith
          nlinarith
        have hneg : -(-2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2) =
            2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by ring
        rw [hneg]; constructor
        · rw [le_div_iff₀ (by positivity)]; linarith
        · rw [div_le_iff₀ (by positivity)]; linarith)
      (fun α _ => ⟨by linarith [(norm_exp_sub_r_bounds hr0 α).1], by linarith [(norm_exp_sub_r_bounds hr0 α).2]⟩)
      (by push_cast; rw [show (2 * Real.pi * (3 : ℝ) ^ 2 / n) * 40 = 720 * Real.pi / n by ring, div_lt_iff₀ hn_pos]; nlinarith)
      (by
        push_cast; unfold phasePhi'
        have harg_le : 1 / 10 + 2 * (2 * Real.pi * (3 : ℝ) / n) ≤ 11 / 100 := by
          have : 2 * (2 * Real.pi * (3 : ℝ) / n) ≤ 1 / 100 := by
            rw [show 2 * (2 * Real.pi * (3 : ℝ) / n) = 12 * Real.pi / n by ring, div_le_iff₀ hn_pos]
            nlinarith only [hn_big, hpi_hi]
          linarith
        have hcos : (99 / 100 : ℝ) ≤ Real.cos (1 / 10 + 2 * (2 * Real.pi * (3 : ℝ) / n)) := by
          have h1 := one_sub_cos_le_half_sq (1 / 10 + 2 * (2 * Real.pi * (3 : ℝ) / n))
          have hsq : (1 / 10 + 2 * (2 * Real.pi * (3 : ℝ) / n)) ^ 2 ≤ (11 / 100 : ℝ) ^ 2 :=
            sq_le_sq' (by linarith [show (0 : ℝ) ≤ 2 * (2 * Real.pi * (3 : ℝ) / n) by positivity]) harg_le
          linarith
        have hden := denom_pos hr0.le hr1 (1 / 10 + 2 * (2 * Real.pi * (3 : ℝ) / n))
        have h1 : (4 : ℝ) ≤ 3 * ((1 - r ^ 2) / (1 - 2 * r * Real.cos (1 / 10 + 2 * (2 * Real.pi * (3 : ℝ) / n)) + r ^ 2)) := by
          rw [mul_div_assoc', le_div_iff₀ hden]
          have hc : 198 / 100 * r ≤ 2 * r * Real.cos (1 / 10 + 2 * (2 * Real.pi * (3 : ℝ) / n)) := by
            nlinarith only [hr0, hcos]
          nlinarith only [hr0, hr_lo, hR2b1, hc]
        linarith [Real.sqrt_nonneg ((2 * Real.pi * (3 : ℝ) ^ 2 / n) * 40)])
      (by
        push_cast; unfold phasePhi'
        have harg_ge : Real.pi / 3 ≤ 106 / 100 - 3 * (2 * Real.pi * (3 : ℝ) / n) := by
          have : 3 * (2 * Real.pi * (3 : ℝ) / n) ≤ 1 / 1000 := by
            rw [show 3 * (2 * Real.pi * (3 : ℝ) / n) = 18 * Real.pi / n by ring, div_le_iff₀ hn_pos]
            nlinarith only [hn_big, hpi_hi]
          linarith
        have hcos : Real.cos (106 / 100 - 3 * (2 * Real.pi * (3 : ℝ) / n)) ≤ 1 / 2 := by
          have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
            (by linarith [show (0 : ℝ) < 3 * (2 * Real.pi * (3 : ℝ) / n) by positivity]) harg_ge
          rwa [Real.cos_pi_div_three] at this
        have hden := denom_pos hr0.le hr1 (106 / 100 - 3 * (2 * Real.pi * (3 : ℝ) / n))
        have hfp : 3 * ((1 - r ^ 2) / (1 - 2 * r * Real.cos (106 / 100 - 3 * (2 * Real.pi * (3 : ℝ) / n)) + r ^ 2)) ≤ 38 / 10 := by
          rw [mul_div_assoc', div_le_iff₀ hden]
          have hc : 2 * r * Real.cos (106 / 100 - 3 * (2 * Real.pi * (3 : ℝ) / n)) ≤ r := by
            nlinarith only [hr0, hcos]
          nlinarith only [hr0, hr_lo, hR2b1, hc]
        have h4sq : 4 * Real.sqrt ((2 * Real.pi * (3 : ℝ) ^ 2 / n) * 40) ≤ 2 / 10 := by
          have hsq : (4 * Real.sqrt ((2 * Real.pi * (3 : ℝ) ^ 2 / n) * 40)) ^ 2 ≤ (2 / 10 : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity),
              show (4 : ℝ) ^ 2 * (2 * Real.pi * 3 ^ 2 / n * 40) = 11520 * Real.pi / n by ring,
              div_le_iff₀ hn_pos]; nlinarith only [hn_big, hpi_hi]
          exact le_of_sq_le_sq_nn (by positivity) (by norm_num) hsq
        linarith)
    rw [show ((3 : ℕ) : ℝ) ^ 2 = 9 by norm_num] at hres
    exact hres
  rcases hD1 with ⟨α₁, hα₁, hw₁⟩
  rcases hD2 with ⟨α₂, hα₂, hw₂⟩
  let v₁ := Complex.exp (Complex.I * ((α₁ + θ_m : ℝ) : ℂ)) - m
  let v₂ := Complex.exp (Complex.I * ((α₂ + θ_m : ℝ) : ℂ)) - m
  let e₁ := ((1 / ‖v₁‖ : ℝ) : ℂ) * v₁
  let e₂ := ((1 / ‖v₂‖ : ℝ) : ℂ) * v₂
  have hdet : (1 / 1600 : ℝ) ≤ |cross e₂ e₁| := by
    rw [cross_unit_rays_eq hm α₁ α₂, cross_two_rays_eq r α₁ α₂]
    have hgap : (4 / 100 : ℝ) ≤ α₁ - α₂ := by linarith [hα₁.1, hα₂.2]
    have hsin_gap : (1 / 100 : ℝ) ≤ Real.sin ((α₁ - α₂) / 2) := by
      linarith [sin_ge_half_mul (by linarith : 0 ≤ (α₁ - α₂) / 2) (by linarith [hα₁.2, hα₂.1])]
    have hcos1 : (1 / 2 : ℝ) ≤ Real.cos (α₁ / 2) := by
      have hsq : (α₁ / 2) ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := sq_le_sq' (by linarith [hα₁.1]) (by linarith [hα₁.2])
      linarith [one_sub_cos_le_half_sq (α₁ / 2)]
    have hcos2 : (1 / 2 : ℝ) ≤ Real.cos (α₂ / 2) := by
      have hsq : (α₂ / 2) ^ 2 ≤ (53 / 100 : ℝ) ^ 2 := sq_le_sq' (by linarith [hα₂.1]) (by linarith [hα₂.2])
      linarith [one_sub_cos_le_half_sq (α₂ / 2)]
    have hsin1_nn : 0 ≤ Real.sin (α₁ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα₁.1]) (by linarith [hα₁.2])
    have hsin2_nn : 0 ≤ Real.sin (α₂ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα₂.1]) (by linarith [hα₂.2])
    have hnum : (1 / 400 : ℝ) ≤ 2 * Real.sin ((α₁ - α₂) / 2) *
        ((1 - r) * Real.cos (α₁ / 2) * Real.cos (α₂ / 2) + (1 + r) * Real.sin (α₁ / 2) * Real.sin (α₂ / 2)) := by
      have h1a : (1 / 3 : ℝ) ≤ (1 - r) * Real.cos (α₁ / 2) := by nlinarith only [hR2b1, hcos1]
      have h1 : (1 / 6 : ℝ) ≤ (1 - r) * Real.cos (α₁ / 2) * Real.cos (α₂ / 2) := by nlinarith only [h1a, hcos2]
      have h2 : 0 ≤ (1 + r) * Real.sin (α₁ / 2) * Real.sin (α₂ / 2) := by positivity
      nlinarith only [hsin_gap, h1, h2]
    have hden_pos : 0 < ‖Complex.exp (Complex.I * (α₂ : ℂ)) - (r : ℂ)‖ *
        ‖Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ)‖ :=
      mul_pos (by linarith [(norm_exp_sub_r_bounds hr0 α₂).1]) (by linarith [(norm_exp_sub_r_bounds hr0 α₁).1])
    have hden_le : ‖Complex.exp (Complex.I * (α₂ : ℂ)) - (r : ℂ)‖ *
        ‖Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ)‖ ≤ 4 := by
      have h1 := (norm_exp_sub_r_bounds hr0 α₁).2
      have h2 := (norm_exp_sub_r_bounds hr0 α₂).2
      have h1_nn := norm_nonneg (Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ))
      have h2_nn := norm_nonneg (Complex.exp (Complex.I * (α₂ : ℂ)) - (r : ℂ))
      nlinarith only [h1, h2, h1_nn, h2_nn, hr1]
    have hnum_pos : 0 < 2 * Real.sin ((α₁ - α₂) / 2) *
        ((1 - r) * Real.cos (α₁ / 2) * Real.cos (α₂ / 2) + (1 + r) * Real.sin (α₁ / 2) * Real.sin (α₂ / 2)) :=
      lt_of_lt_of_le (by norm_num) hnum
    rw [abs_of_pos (div_pos hnum_pos hden_pos)]
    calc (1 / 1600 : ℝ) = (1 / 400) / 4 := by norm_num
      _ ≤ _ := div_le_div₀ hnum_pos.le hnum hden_pos hden_le
  refine (area_le_of_two_dirs (by norm_num : (0 : ℝ) < 1 / 1600) hdet hw₂ hw₁).trans ?_
  have hsq : Real.sqrt ((2 * Real.pi * 9 / n) * 40) * Real.sqrt ((2 * Real.pi / n) * 40) =
      (240 * Real.pi) / n := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show (2 * Real.pi * 9 / n) * 40 * ((2 * Real.pi / n) * 40) = (240 * Real.pi / n) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have heq : 4608 * ((9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi * 9 / n) * 40) * 2) *
      ((9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi / n) * 40) * 2) / (1 / 1600) =
      (4608 * 1600 * 81 * Real.pi ^ 2 / (n : ℝ) ^ 2) *
        (Real.sqrt ((2 * Real.pi * 9 / n) * 40) * Real.sqrt ((2 * Real.pi / n) * 40)) := by ring
  rw [heq, hsq, show (4608 * 1600 * 81 * Real.pi ^ 2 / (n : ℝ) ^ 2) * (240 * Real.pi / n) =
    (4608 * 1600 * 81 * 240 * Real.pi ^ 3) / (n : ℝ) ^ 3 by ring]
  exact div_le_div_of_nonneg_right (by have hpi3 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 3; linarith) (by positivity)

private lemma regime_R2b2_D1 {n : ℕ} (hn : 10 ^ 8 ≤ n)
    {r θ_m : ℝ} (hr_lo : 1 / 3 < r) (hR2b2 : r ≤ 1 / 2)
    (hθ_m : |θ_m| ≤ Real.pi / n)
    {m h₁ h₂ : ℂ} (hm : m = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)))
    (hseg₁' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₁ ∈ uCut n)
    (hseg₂' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₂ ∈ uCut n)
    (hh₁ : ‖h₁‖ ≤ 3 / (n : ℝ)) (hh₂ : ‖h₂‖ ≤ 3 / (n : ℝ)) :
    ∃ α₁ ∈ Icc (9 / 10 : ℝ) (9 / 5),
      let v₁ := Complex.exp (Complex.I * ((α₁ + θ_m : ℝ) : ℂ)) - m
      let e₁ := ((1 / ‖v₁‖ : ℝ) : ℂ) * v₁
      |cross h₁ e₁| ≤ (9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi / n) * 40) * 2 ∧
      |cross h₂ e₁| ≤ (9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi / n) * 40) * 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_big : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hres := dsd_interval_width hn hr0 hr1 hθ_m hm hseg₁' hseg₂' hh₁ hh₂ 1 le_rfl 1
      (a_lo := 9 / 10) (a_hi := 9 / 5) (pp_lo := 1 / 100) (pp_hi := 40)
      (dist_lo := 1 / 2) (dist_hi := 2)
      (by rw [div_lt_iff₀ hn_pos]; nlinarith) (by linarith)
      (by have : 6 * (2 * Real.pi * 1 / n) ≤ 1 / 1000 := by
            rw [show 6 * (2 * Real.pi * 1 / n) = 12 * Real.pi / n by ring, div_le_iff₀ hn_pos]; nlinarith
          push_cast; linarith)
      (by norm_num) (by norm_num) (by rw [div_le_iff₀ hn_pos]; linarith) (by norm_num)
      (fun α hα => by
        unfold phasePhi''
        have hD_lo : (1 / 4 : ℝ) ≤ 1 - 2 * r * Real.cos α + r ^ 2 := by
          have := Real.cos_le_one α; nlinarith
        have hD_hi : 1 - 2 * r * Real.cos α + r ^ 2 ≤ 9 / 4 := by
          have := Real.neg_one_le_cos α; nlinarith
        have hD2_lo : (1 / 16 : ℝ) ≤ (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by nlinarith
        have hD2_hi : (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 ≤ 81 / 16 := by nlinarith
        have hsin_lo : (1 / 4 : ℝ) ≤ Real.sin α := by
          by_cases hle : α ≤ Real.pi / 2
          · linarith [sin_ge_half_mul (by linarith [hα.1]) hle, hα.1]
          · rw [← Real.sin_pi_sub α]
            linarith [sin_ge_half_mul (by linarith [hα.2] : 0 ≤ Real.pi - α) (by linarith), hα.2]
        have hsin_hi : Real.sin α ≤ 1 := Real.sin_le_one α
        have h1r2_lo : (3 / 4 : ℝ) ≤ 1 - r ^ 2 := by nlinarith
        have h1r2_hi : 1 - r ^ 2 ≤ 1 := by nlinarith
        have hnum_lo : (1 / 8 : ℝ) ≤ 2 * r * (1 - r ^ 2) * Real.sin α := by
          have : (1 / 2 : ℝ) ≤ 2 * r * (1 - r ^ 2) := by nlinarith
          nlinarith
        have hnum_hi : 2 * r * (1 - r ^ 2) * Real.sin α ≤ 1 := by
          have : 2 * r * (1 - r ^ 2) ≤ 1 := by nlinarith
          nlinarith
        have hneg : -(-2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2) =
            2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by ring
        rw [hneg]; constructor
        · rw [le_div_iff₀ (by positivity)]; linarith
        · rw [div_le_iff₀ (by positivity)]; linarith)
      (fun α _ => ⟨by linarith [(norm_exp_sub_r_bounds hr0 α).1], by linarith [(norm_exp_sub_r_bounds hr0 α).2]⟩)
      (by push_cast; rw [show (2 * Real.pi * (1 : ℝ) ^ 2 / n) * 40 = 80 * Real.pi / n by ring, div_lt_iff₀ hn_pos]; nlinarith)
      (by
        push_cast; unfold phasePhi'
        have harg_le : 9 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n) ≤ 91 / 100 := by
          have : 2 * (2 * Real.pi * (1 : ℝ) / n) ≤ 1 / 100 := by
            rw [show 2 * (2 * Real.pi * (1 : ℝ) / n) = 4 * Real.pi / n by ring, div_le_iff₀ hn_pos]
            nlinarith only [hn_big, hpi_hi]
          linarith
        have hcos : (1 / 2 : ℝ) < Real.cos (9 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n)) := by
          have h1 := one_sub_cos_le_half_sq (9 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n))
          have hsq : (9 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n)) ^ 2 ≤ (91 / 100 : ℝ) ^ 2 :=
            sq_le_sq' (by linarith [show (0 : ℝ) ≤ 2 * (2 * Real.pi * (1 : ℝ) / n) by positivity]) harg_le
          linarith
        have hden := denom_pos hr0.le hr1 (9 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n))
        have h1 : (1 : ℝ) ≤ (1 - r ^ 2) / (1 - 2 * r * Real.cos (9 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n)) + r ^ 2) := by
          rw [one_le_div hden]
          have hc : r ≤ 2 * r * Real.cos (9 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n)) := by
            nlinarith only [hr0, hcos]
          nlinarith only [hr0, hR2b2, hc]
        linarith [Real.sqrt_nonneg ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * 40)])
      (by
        push_cast; unfold phasePhi'
        have harg_ge : (179 / 100 : ℝ) ≤ 9 / 5 - 3 * (2 * Real.pi * (1 : ℝ) / n) := by
          have : 3 * (2 * Real.pi * (1 : ℝ) / n) ≤ 1 / 100 := by
            rw [show 3 * (2 * Real.pi * (1 : ℝ) / n) = 6 * Real.pi / n by ring, div_le_iff₀ hn_pos]
            nlinarith only [hn_big, hpi_hi]
          linarith
        have hcos : Real.cos (9 / 5 - 3 * (2 * Real.pi * (1 : ℝ) / n)) ≤ -(1 / 10) := by
          have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num)
            (by linarith [show (0 : ℝ) < 3 * (2 * Real.pi * (1 : ℝ) / n) by positivity]) harg_ge
          have h2 : Real.cos (179 / 100) = -Real.sin (179 / 100 - Real.pi / 2) := by
            conv_lhs => rw [show (179 / 100 : ℝ) = (179 / 100 - Real.pi / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
          have h3 := sin_ge_half_mul (by linarith : 0 ≤ (179 / 100 : ℝ) - Real.pi / 2) (by linarith)
          linarith
        have hden := denom_pos hr0.le hr1 (9 / 5 - 3 * (2 * Real.pi * (1 : ℝ) / n))
        have hfp : (1 - r ^ 2) / (1 - 2 * r * Real.cos (9 / 5 - 3 * (2 * Real.pi * (1 : ℝ) / n)) + r ^ 2) ≤ 98 / 100 := by
          rw [div_le_iff₀ hden]
          have hc : 2 / 10 * r ≤ -2 * r * Real.cos (9 / 5 - 3 * (2 * Real.pi * (1 : ℝ) / n)) := by
            nlinarith only [hr0, hcos]
          nlinarith only [hr0, hr_lo, hR2b2, hc]
        have h4sq : 4 * Real.sqrt ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * 40) ≤ 2 / 100 := by
          have hsq : (4 * Real.sqrt ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * 40)) ^ 2 ≤ (2 / 100 : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity),
              show (4 : ℝ) ^ 2 * (2 * Real.pi * 1 ^ 2 / n * 40) = 1280 * Real.pi / n by ring,
              div_le_iff₀ hn_pos]; nlinarith only [hn_big, hpi_hi]
          exact le_of_sq_le_sq_nn (by positivity) (by norm_num) hsq
        linarith)
  simpa using hres

private lemma regime_R2b2_le {n : ℕ} (hn : 10 ^ 8 ≤ n)
    {r θ_m : ℝ} (hr_lo : 1 / 3 < r) (hR2b2 : r ≤ 1 / 2)
    (hθ_m : |θ_m| ≤ Real.pi / n)
    {m h₁ h₂ : ℂ} (hm : m = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)))
    (hseg₁' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₁ ∈ uCut n)
    (hseg₂' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₂ ∈ uCut n)
    (hh₁ : ‖h₁‖ ≤ 3 / (n : ℝ)) (hh₂ : ‖h₂‖ ≤ 3 / (n : ℝ)) :
    2304 * |cross h₁ h₂| ≤ 10 ^ 14 / (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_big : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hD1 := regime_R2b2_D1 hn hr_lo hR2b2 hθ_m hm hseg₁' hseg₂' hh₁ hh₂
  have hD2 : ∃ α₂ ∈ Icc (1 / 10 : ℝ) (4 / 5),
      let v₂ := Complex.exp (Complex.I * ((α₂ + θ_m : ℝ) : ℂ)) - m
      let e₂ := ((1 / ‖v₂‖ : ℝ) : ℂ) * v₂
      |cross h₁ e₂| ≤ (9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi * 4 / n) * 40) * 2 ∧
      |cross h₂ e₂| ≤ (9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi * 4 / n) * 40) * 2 := by
    have hres := dsd_interval_width hn hr0 hr1 hθ_m hm hseg₁' hseg₂' hh₁ hh₂ 2 (by norm_num) 3
      (a_lo := 1 / 10) (a_hi := 4 / 5) (pp_lo := 1 / 1000) (pp_hi := 40)
      (dist_lo := 1 / 2) (dist_hi := 2)
      (by rw [div_lt_iff₀ hn_pos]; nlinarith) (by linarith)
      (by have : 6 * (2 * Real.pi * 2 / n) ≤ 1 / 1000 := by
            rw [show 6 * (2 * Real.pi * 2 / n) = 24 * Real.pi / n by ring, div_le_iff₀ hn_pos]; nlinarith
          push_cast; linarith)
      (by norm_num) (by norm_num) (by rw [div_le_iff₀ hn_pos]; linarith) (by norm_num)
      (fun α hα => by
        unfold phasePhi''
        have hD_lo : (1 / 4 : ℝ) ≤ 1 - 2 * r * Real.cos α + r ^ 2 := by
          have := Real.cos_le_one α; nlinarith
        have hD_hi : 1 - 2 * r * Real.cos α + r ^ 2 ≤ 9 / 4 := by
          have := Real.neg_one_le_cos α; nlinarith
        have hD2_lo : (1 / 16 : ℝ) ≤ (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by nlinarith
        have hD2_hi : (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 ≤ 81 / 16 := by nlinarith
        have hsin_lo : (1 / 20 : ℝ) ≤ Real.sin α := by
          linarith [sin_ge_half_mul (by linarith [hα.1]) (by linarith [hα.2] : α ≤ Real.pi / 2), hα.1]
        have hsin_hi : Real.sin α ≤ 1 := Real.sin_le_one α
        have h1r2_lo : (3 / 4 : ℝ) ≤ 1 - r ^ 2 := by nlinarith
        have h1r2_hi : 1 - r ^ 2 ≤ 1 := by nlinarith
        have hnum_lo : (1 / 40 : ℝ) ≤ 2 * r * (1 - r ^ 2) * Real.sin α := by
          have : (1 / 2 : ℝ) ≤ 2 * r * (1 - r ^ 2) := by nlinarith
          nlinarith
        have hnum_hi : 2 * r * (1 - r ^ 2) * Real.sin α ≤ 1 := by
          have : 2 * r * (1 - r ^ 2) ≤ 1 := by nlinarith
          nlinarith
        have hneg : -(-2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2) =
            2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by ring
        rw [hneg]; constructor
        · rw [le_div_iff₀ (by positivity)]; linarith
        · rw [div_le_iff₀ (by positivity)]; linarith)
      (fun α _ => ⟨by linarith [(norm_exp_sub_r_bounds hr0 α).1], by linarith [(norm_exp_sub_r_bounds hr0 α).2]⟩)
      (by push_cast; rw [show (2 * Real.pi * (2 : ℝ) ^ 2 / n) * 40 = 320 * Real.pi / n by ring, div_lt_iff₀ hn_pos]; nlinarith)
      (by
        push_cast; unfold phasePhi'
        have harg_le : 1 / 10 + 2 * (2 * Real.pi * (2 : ℝ) / n) ≤ 11 / 100 := by
          have : 2 * (2 * Real.pi * (2 : ℝ) / n) ≤ 1 / 100 := by
            rw [show 2 * (2 * Real.pi * (2 : ℝ) / n) = 8 * Real.pi / n by ring, div_le_iff₀ hn_pos]
            nlinarith only [hn_big, hpi_hi]
          linarith
        have hcos : (99 / 100 : ℝ) ≤ Real.cos (1 / 10 + 2 * (2 * Real.pi * (2 : ℝ) / n)) := by
          have h1 := one_sub_cos_le_half_sq (1 / 10 + 2 * (2 * Real.pi * (2 : ℝ) / n))
          have hsq : (1 / 10 + 2 * (2 * Real.pi * (2 : ℝ) / n)) ^ 2 ≤ (11 / 100 : ℝ) ^ 2 :=
            sq_le_sq' (by linarith [show (0 : ℝ) ≤ 2 * (2 * Real.pi * (2 : ℝ) / n) by positivity]) harg_le
          linarith
        have hden := denom_pos hr0.le hr1 (1 / 10 + 2 * (2 * Real.pi * (2 : ℝ) / n))
        have h1 : (3 : ℝ) ≤ 2 * ((1 - r ^ 2) / (1 - 2 * r * Real.cos (1 / 10 + 2 * (2 * Real.pi * (2 : ℝ) / n)) + r ^ 2)) := by
          rw [mul_div_assoc', le_div_iff₀ hden]
          have hc : 198 / 100 * r ≤ 2 * r * Real.cos (1 / 10 + 2 * (2 * Real.pi * (2 : ℝ) / n)) := by
            nlinarith only [hr0, hcos]
          nlinarith only [hr0, hr_lo, hR2b2, hc]
        linarith [Real.sqrt_nonneg ((2 * Real.pi * (2 : ℝ) ^ 2 / n) * 40)])
      (by
        push_cast; unfold phasePhi'
        have harg_ge : Real.pi / 4 ≤ 4 / 5 - 3 * (2 * Real.pi * (2 : ℝ) / n) := by
          have : 3 * (2 * Real.pi * (2 : ℝ) / n) ≤ 1 / 1000 := by
            rw [show 3 * (2 * Real.pi * (2 : ℝ) / n) = 12 * Real.pi / n by ring, div_le_iff₀ hn_pos]
            nlinarith only [hn_big, hpi_hi]
          linarith
        have hcos : Real.cos (4 / 5 - 3 * (2 * Real.pi * (2 : ℝ) / n)) ≤ 71 / 100 := by
          have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
            (by linarith [show (0 : ℝ) < 3 * (2 * Real.pi * (2 : ℝ) / n) by positivity]) harg_ge
          rw [Real.cos_pi_div_four] at h1
          have hsq2 : Real.sqrt 2 ≤ 1.42 :=
            le_of_sq_le_sq_nn (Real.sqrt_nonneg 2) (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
          linarith
        have hden := denom_pos hr0.le hr1 (4 / 5 - 3 * (2 * Real.pi * (2 : ℝ) / n))
        have hfp : 2 * ((1 - r ^ 2) / (1 - 2 * r * Real.cos (4 / 5 - 3 * (2 * Real.pi * (2 : ℝ) / n)) + r ^ 2)) ≤ 29 / 10 := by
          rw [mul_div_assoc', div_le_iff₀ hden]
          have hc : 2 * r * Real.cos (4 / 5 - 3 * (2 * Real.pi * (2 : ℝ) / n)) ≤ 142 / 100 * r := by
            nlinarith only [hr0, hcos]
          nlinarith only [hr0, hr_lo, hR2b2, hc]
        have h4sq : 4 * Real.sqrt ((2 * Real.pi * (2 : ℝ) ^ 2 / n) * 40) ≤ 1 / 10 := by
          have hsq : (4 * Real.sqrt ((2 * Real.pi * (2 : ℝ) ^ 2 / n) * 40)) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity),
              show (4 : ℝ) ^ 2 * (2 * Real.pi * 2 ^ 2 / n * 40) = 5120 * Real.pi / n by ring,
              div_le_iff₀ hn_pos]; nlinarith only [hn_big, hpi_hi]
          exact le_of_sq_le_sq_nn (by positivity) (by norm_num) hsq
        linarith)
    rw [show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num] at hres
    exact hres
  rcases hD1 with ⟨α₁, hα₁, hw₁⟩
  rcases hD2 with ⟨α₂, hα₂, hw₂⟩
  let v₁ := Complex.exp (Complex.I * ((α₁ + θ_m : ℝ) : ℂ)) - m
  let v₂ := Complex.exp (Complex.I * ((α₂ + θ_m : ℝ) : ℂ)) - m
  let e₁ := ((1 / ‖v₁‖ : ℝ) : ℂ) * v₁
  let e₂ := ((1 / ‖v₂‖ : ℝ) : ℂ) * v₂
  have hdet : (1 / 1000 : ℝ) ≤ |cross e₂ e₁| := by
    rw [cross_unit_rays_eq hm α₁ α₂, cross_two_rays_eq r α₁ α₂]
    have hgap : (1 / 10 : ℝ) ≤ α₁ - α₂ := by linarith [hα₁.1, hα₂.2]
    have hsin_gap : (1 / 40 : ℝ) ≤ Real.sin ((α₁ - α₂) / 2) := by
      linarith [sin_ge_half_mul (by linarith : 0 ≤ (α₁ - α₂) / 2) (by linarith [hα₁.2, hα₂.1])]
    have hcos1 : (1 / 2 : ℝ) ≤ Real.cos (α₁ / 2) := by
      have hsq : (α₁ / 2) ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := sq_le_sq' (by linarith [hα₁.1]) (by linarith [hα₁.2])
      linarith [one_sub_cos_le_half_sq (α₁ / 2)]
    have hcos2 : (1 / 2 : ℝ) ≤ Real.cos (α₂ / 2) := by
      have hsq : (α₂ / 2) ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := sq_le_sq' (by linarith [hα₂.1]) (by linarith [hα₂.2])
      linarith [one_sub_cos_le_half_sq (α₂ / 2)]
    have hsin1_nn : 0 ≤ Real.sin (α₁ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα₁.1]) (by linarith [hα₁.2])
    have hsin2_nn : 0 ≤ Real.sin (α₂ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα₂.1]) (by linarith [hα₂.2])
    have hnum : (4 / 1000 : ℝ) ≤ 2 * Real.sin ((α₁ - α₂) / 2) *
        ((1 - r) * Real.cos (α₁ / 2) * Real.cos (α₂ / 2) + (1 + r) * Real.sin (α₁ / 2) * Real.sin (α₂ / 2)) := by
      have h1a : (1 / 4 : ℝ) ≤ (1 - r) * Real.cos (α₁ / 2) := by nlinarith only [hR2b2, hcos1]
      have h1 : (1 / 8 : ℝ) ≤ (1 - r) * Real.cos (α₁ / 2) * Real.cos (α₂ / 2) := by nlinarith only [h1a, hcos2]
      have h2 : 0 ≤ (1 + r) * Real.sin (α₁ / 2) * Real.sin (α₂ / 2) := by positivity
      nlinarith only [hsin_gap, h1, h2]
    have hden_pos : 0 < ‖Complex.exp (Complex.I * (α₂ : ℂ)) - (r : ℂ)‖ *
        ‖Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ)‖ :=
      mul_pos (by linarith [(norm_exp_sub_r_bounds hr0 α₂).1]) (by linarith [(norm_exp_sub_r_bounds hr0 α₁).1])
    have hden_le : ‖Complex.exp (Complex.I * (α₂ : ℂ)) - (r : ℂ)‖ *
        ‖Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ)‖ ≤ 4 := by
      have h1 := (norm_exp_sub_r_bounds hr0 α₁).2
      have h2 := (norm_exp_sub_r_bounds hr0 α₂).2
      have h1_nn := norm_nonneg (Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ))
      have h2_nn := norm_nonneg (Complex.exp (Complex.I * (α₂ : ℂ)) - (r : ℂ))
      nlinarith only [h1, h2, h1_nn, h2_nn, hr1]
    have hnum_pos : 0 < 2 * Real.sin ((α₁ - α₂) / 2) *
        ((1 - r) * Real.cos (α₁ / 2) * Real.cos (α₂ / 2) + (1 + r) * Real.sin (α₁ / 2) * Real.sin (α₂ / 2)) :=
      lt_of_lt_of_le (by norm_num) hnum
    rw [abs_of_pos (div_pos hnum_pos hden_pos)]
    calc (1 / 1000 : ℝ) = (4 / 1000) / 4 := by norm_num
      _ ≤ _ := div_le_div₀ hnum_pos.le hnum hden_pos hden_le
  refine (area_le_of_two_dirs (by norm_num : (0 : ℝ) < 1 / 1000) hdet hw₂ hw₁).trans ?_
  have hsq : Real.sqrt ((2 * Real.pi * 4 / n) * 40) * Real.sqrt ((2 * Real.pi / n) * 40) =
      (160 * Real.pi) / n := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show (2 * Real.pi * 4 / n) * 40 * ((2 * Real.pi / n) * 40) = (160 * Real.pi / n) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have heq : 4608 * ((9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi * 4 / n) * 40) * 2) *
      ((9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi / n) * 40) * 2) / (1 / 1000) =
      (4608 * 1000 * 81 * Real.pi ^ 2 / (n : ℝ) ^ 2) *
        (Real.sqrt ((2 * Real.pi * 4 / n) * 40) * Real.sqrt ((2 * Real.pi / n) * 40)) := by ring
  rw [heq, hsq, show (4608 * 1000 * 81 * Real.pi ^ 2 / (n : ℝ) ^ 2) * (160 * Real.pi / n) =
    (4608 * 1000 * 81 * 160 * Real.pi ^ 3) / (n : ℝ) ^ 3 by ring]
  exact div_le_div_of_nonneg_right (by have hpi3 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 3; linarith) (by positivity)

private lemma regime_R2b3_D1 {n : ℕ} (hn : 10 ^ 8 ≤ n)
    {r θ_m : ℝ} (hr_lo : 1 / 2 < r) (hR2b3 : r ≤ 3 / 4)
    (hθ_m : |θ_m| ≤ Real.pi / n)
    {m h₁ h₂ : ℂ} (hm : m = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)))
    (hseg₁' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₁ ∈ uCut n)
    (hseg₂' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₂ ∈ uCut n)
    (hh₁ : ‖h₁‖ ≤ 3 / (n : ℝ)) (hh₂ : ‖h₂‖ ≤ 3 / (n : ℝ)) :
    ∃ α₁ ∈ Icc (65 / 100 : ℝ) (9 / 5),
      let v₁ := Complex.exp (Complex.I * ((α₁ + θ_m : ℝ) : ℂ)) - m
      let e₁ := ((1 / ‖v₁‖ : ℝ) : ℂ) * v₁
      |cross h₁ e₁| ≤ (9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi / n) * 600) * 2 ∧
      |cross h₂ e₁| ≤ (9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi / n) * 600) * 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_big : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hres := dsd_interval_width hn hr0 hr1 hθ_m hm hseg₁' hseg₂' hh₁ hh₂ 1 le_rfl 1
      (a_lo := 65 / 100) (a_hi := 9 / 5) (pp_lo := 1 / 100) (pp_hi := 600)
      (dist_lo := 1 / 4) (dist_hi := 2)
      (by rw [div_lt_iff₀ hn_pos]; nlinarith) (by linarith)
      (by have : 6 * (2 * Real.pi * 1 / n) ≤ 1 / 1000 := by
            rw [show 6 * (2 * Real.pi * 1 / n) = 12 * Real.pi / n by ring, div_le_iff₀ hn_pos]; nlinarith
          push_cast; linarith)
      (by norm_num) (by norm_num) (by rw [div_le_iff₀ hn_pos]; linarith) (by norm_num)
      (fun α hα => by
        unfold phasePhi''
        have hD_lo : (1 / 16 : ℝ) ≤ 1 - 2 * r * Real.cos α + r ^ 2 := by
          have := Real.cos_le_one α; nlinarith
        have hD_hi : 1 - 2 * r * Real.cos α + r ^ 2 ≤ 49 / 16 := by
          have := Real.neg_one_le_cos α; nlinarith
        have hD2_lo : (1 / 256 : ℝ) ≤ (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by nlinarith
        have hD2_hi : (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 ≤ 2401 / 256 := by nlinarith
        have hsin_lo : (1 / 4 : ℝ) ≤ Real.sin α := by
          by_cases hle : α ≤ Real.pi / 2
          · linarith [sin_ge_half_mul (by linarith [hα.1]) hle, hα.1]
          · rw [← Real.sin_pi_sub α]
            linarith [sin_ge_half_mul (by linarith [hα.2] : 0 ≤ Real.pi - α) (by linarith), hα.2]
        have hsin_hi : Real.sin α ≤ 1 := Real.sin_le_one α
        have h1r2_lo : (7 / 16 : ℝ) ≤ 1 - r ^ 2 := by nlinarith
        have h1r2_hi : 1 - r ^ 2 ≤ 1 := by nlinarith
        have hnum_lo : (7 / 64 : ℝ) ≤ 2 * r * (1 - r ^ 2) * Real.sin α := by
          have : (7 / 16 : ℝ) ≤ 2 * r * (1 - r ^ 2) := by nlinarith
          nlinarith
        have hnum_hi : 2 * r * (1 - r ^ 2) * Real.sin α ≤ 3 / 2 := by
          have : 2 * r * (1 - r ^ 2) ≤ 3 / 2 := by nlinarith
          nlinarith
        have hneg : -(-2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2) =
            2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by ring
        rw [hneg]; constructor
        · rw [le_div_iff₀ (by positivity)]; linarith
        · rw [div_le_iff₀ (by positivity)]; linarith)
      (fun α _ => ⟨by linarith [(norm_exp_sub_r_bounds hr0 α).1], by linarith [(norm_exp_sub_r_bounds hr0 α).2]⟩)
      (by push_cast; rw [show (2 * Real.pi * (1 : ℝ) ^ 2 / n) * 600 = 1200 * Real.pi / n by ring, div_lt_iff₀ hn_pos]; nlinarith)
      (by
        push_cast; unfold phasePhi'
        have harg_le : 65 / 100 + 2 * (2 * Real.pi * (1 : ℝ) / n) ≤ 66 / 100 := by
          have : 2 * (2 * Real.pi * (1 : ℝ) / n) ≤ 1 / 100 := by
            rw [show 2 * (2 * Real.pi * (1 : ℝ) / n) = 4 * Real.pi / n by ring, div_le_iff₀ hn_pos]
            nlinarith only [hn_big, hpi_hi]
          linarith
        have hcos : (78 / 100 : ℝ) ≤ Real.cos (65 / 100 + 2 * (2 * Real.pi * (1 : ℝ) / n)) := by
          have h1 := one_sub_cos_le_half_sq (65 / 100 + 2 * (2 * Real.pi * (1 : ℝ) / n))
          have hsq : (65 / 100 + 2 * (2 * Real.pi * (1 : ℝ) / n)) ^ 2 ≤ (66 / 100 : ℝ) ^ 2 :=
            sq_le_sq' (by linarith [show (0 : ℝ) ≤ 2 * (2 * Real.pi * (1 : ℝ) / n) by positivity]) harg_le
          linarith
        have hden := denom_pos hr0.le hr1 (65 / 100 + 2 * (2 * Real.pi * (1 : ℝ) / n))
        have h1 : (1 : ℝ) ≤ (1 - r ^ 2) / (1 - 2 * r * Real.cos (65 / 100 + 2 * (2 * Real.pi * (1 : ℝ) / n)) + r ^ 2) := by
          rw [one_le_div hden]
          have hc : 156 / 100 * r ≤ 2 * r * Real.cos (65 / 100 + 2 * (2 * Real.pi * (1 : ℝ) / n)) := by
            nlinarith only [hr0, hcos]
          nlinarith only [hr0, hR2b3, hc]
        linarith [Real.sqrt_nonneg ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * 600)])
      (by
        push_cast; unfold phasePhi'
        have harg_ge : (179 / 100 : ℝ) ≤ 9 / 5 - 3 * (2 * Real.pi * (1 : ℝ) / n) := by
          have : 3 * (2 * Real.pi * (1 : ℝ) / n) ≤ 1 / 100 := by
            rw [show 3 * (2 * Real.pi * (1 : ℝ) / n) = 6 * Real.pi / n by ring, div_le_iff₀ hn_pos]
            nlinarith only [hn_big, hpi_hi]
          linarith
        have hcos : Real.cos (9 / 5 - 3 * (2 * Real.pi * (1 : ℝ) / n)) ≤ -(1 / 10) := by
          have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num)
            (by linarith [show (0 : ℝ) < 3 * (2 * Real.pi * (1 : ℝ) / n) by positivity]) harg_ge
          have h2 : Real.cos (179 / 100) = -Real.sin (179 / 100 - Real.pi / 2) := by
            conv_lhs => rw [show (179 / 100 : ℝ) = (179 / 100 - Real.pi / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
          have h3 := sin_ge_half_mul (by linarith : 0 ≤ (179 / 100 : ℝ) - Real.pi / 2) (by linarith)
          linarith
        have hden := denom_pos hr0.le hr1 (9 / 5 - 3 * (2 * Real.pi * (1 : ℝ) / n))
        have hfp : (1 - r ^ 2) / (1 - 2 * r * Real.cos (9 / 5 - 3 * (2 * Real.pi * (1 : ℝ) / n)) + r ^ 2) ≤ 9 / 10 := by
          rw [div_le_iff₀ hden]
          have hc : 2 / 10 * r ≤ -2 * r * Real.cos (9 / 5 - 3 * (2 * Real.pi * (1 : ℝ) / n)) := by
            nlinarith only [hr0, hcos]
          nlinarith only [hr0, hr_lo, hR2b3, hc]
        have h4sq : 4 * Real.sqrt ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * 600) ≤ 1 / 10 := by
          have hsq : (4 * Real.sqrt ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * 600)) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity),
              show (4 : ℝ) ^ 2 * (2 * Real.pi * 1 ^ 2 / n * 600) = 19200 * Real.pi / n by ring,
              div_le_iff₀ hn_pos]; nlinarith only [hn_big, hpi_hi]
          exact le_of_sq_le_sq_nn (by positivity) (by norm_num) hsq
        linarith)
  simpa using hres

private lemma regime_R2b3_D2 {n : ℕ} (hn : 10 ^ 8 ≤ n)
    {r θ_m : ℝ} (hr_lo : 1 / 2 < r) (hR2b3 : r ≤ 3 / 4)
    (hθ_m : |θ_m| ≤ Real.pi / n)
    {m h₁ h₂ : ℂ} (hm : m = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)))
    (hseg₁' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₁ ∈ uCut n)
    (hseg₂' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₂ ∈ uCut n)
    (hh₁ : ‖h₁‖ ≤ 3 / (n : ℝ)) (hh₂ : ‖h₂‖ ≤ 3 / (n : ℝ)) :
    ∃ α₂ ∈ Icc (1 / 10 : ℝ) (60 / 100),
      let v₂ := Complex.exp (Complex.I * ((α₂ + θ_m : ℝ) : ℂ)) - m
      let e₂ := ((1 / ‖v₂‖ : ℝ) : ℂ) * v₂
      |cross h₁ e₂| ≤ (9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi / n) * 600) * 2 ∧
      |cross h₂ e₂| ≤ (9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi / n) * 600) * 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_big : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hres := dsd_interval_width hn hr0 hr1 hθ_m hm hseg₁' hseg₂' hh₁ hh₂ 1 le_rfl 2
    (a_lo := 1 / 10) (a_hi := 60 / 100) (pp_lo := 1 / 1000) (pp_hi := 600)
    (dist_lo := 1 / 4) (dist_hi := 2)
    (by rw [div_lt_iff₀ hn_pos]; nlinarith only [hn_big, hpi_hi]) (by linarith)
    (by have : 6 * (2 * Real.pi * 1 / n) ≤ 1 / 1000 := by
          rw [show 6 * (2 * Real.pi * 1 / n) = 12 * Real.pi / n by ring, div_le_iff₀ hn_pos]
          nlinarith only [hn_big, hpi_hi]
        push_cast; linarith)
    (by norm_num) (by norm_num) (by rw [div_le_iff₀ hn_pos]; linarith) (by norm_num)
    (fun α hα => by
      unfold phasePhi''
      have hD_lo : (1 / 16 : ℝ) ≤ 1 - 2 * r * Real.cos α + r ^ 2 := by
        have := Real.cos_le_one α; nlinarith only [hr0, hR2b3, this]
      have hD_hi : 1 - 2 * r * Real.cos α + r ^ 2 ≤ 49 / 16 := by
        have := Real.neg_one_le_cos α; nlinarith only [hr0, hR2b3, this]
      have hD2_lo : (1 / 256 : ℝ) ≤ (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by nlinarith only [hD_lo]
      have hD2_hi : (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 ≤ 2401 / 256 := by nlinarith only [hD_lo, hD_hi]
      have hsin_lo : (1 / 20 : ℝ) ≤ Real.sin α := by
        linarith [sin_ge_half_mul (by linarith [hα.1]) (by linarith [hα.2] : α ≤ Real.pi / 2), hα.1]
      have hsin_hi : Real.sin α ≤ 1 := Real.sin_le_one α
      have h1r2_lo : (7 / 16 : ℝ) ≤ 1 - r ^ 2 := by nlinarith only [hr0, hR2b3]
      have h1r2_hi : 1 - r ^ 2 ≤ 1 := by nlinarith only [hr0]
      have hnum_lo : (7 / 320 : ℝ) ≤ 2 * r * (1 - r ^ 2) * Real.sin α := by
        have : (7 / 16 : ℝ) ≤ 2 * r * (1 - r ^ 2) := by nlinarith only [hr_lo, h1r2_lo]
        nlinarith only [this, hsin_lo]
      have hnum_hi : 2 * r * (1 - r ^ 2) * Real.sin α ≤ 3 / 2 := by
        have : 2 * r * (1 - r ^ 2) ≤ 3 / 2 := by nlinarith only [hr0, hR2b3, h1r2_hi]
        nlinarith only [this, hsin_lo, hsin_hi, hr0, h1r2_lo]
      have hneg : -(-2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2) =
          2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by ring
      rw [hneg]; constructor
      · rw [le_div_iff₀ (by positivity)]; linarith
      · rw [div_le_iff₀ (by positivity)]; linarith)
    (fun α _ => ⟨by linarith [(norm_exp_sub_r_bounds hr0 α).1], by linarith [(norm_exp_sub_r_bounds hr0 α).2]⟩)
    (by push_cast; rw [show (2 * Real.pi * (1 : ℝ) ^ 2 / n) * 600 = 1200 * Real.pi / n by ring, div_lt_iff₀ hn_pos]; nlinarith only [hn_big, hpi_hi])
    (by
      push_cast; unfold phasePhi'
      have harg_le : 1 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n) ≤ 11 / 100 := by
        have : 2 * (2 * Real.pi * (1 : ℝ) / n) ≤ 1 / 100 := by
          rw [show 2 * (2 * Real.pi * (1 : ℝ) / n) = 4 * Real.pi / n by ring, div_le_iff₀ hn_pos]
          nlinarith only [hn_big, hpi_hi]
        linarith
      have hcos : (99 / 100 : ℝ) ≤ Real.cos (1 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n)) := by
        have h1 := one_sub_cos_le_half_sq (1 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n))
        have hsq : (1 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n)) ^ 2 ≤ (11 / 100 : ℝ) ^ 2 :=
          sq_le_sq' (by linarith [show (0 : ℝ) ≤ 2 * (2 * Real.pi * (1 : ℝ) / n) by positivity]) harg_le
        linarith
      have hden := denom_pos hr0.le hr1 (1 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n))
      have h1 : (2 : ℝ) ≤ (1 - r ^ 2) / (1 - 2 * r * Real.cos (1 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n)) + r ^ 2) := by
        rw [le_div_iff₀ hden]
        have hc : 198 / 100 * r ≤ 2 * r * Real.cos (1 / 10 + 2 * (2 * Real.pi * (1 : ℝ) / n)) := by
          nlinarith only [hr0, hcos]
        nlinarith only [hr0, hr_lo, hR2b3, hc]
      linarith [Real.sqrt_nonneg ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * 600)])
    (by
      push_cast; unfold phasePhi'
      have harg_ge : (59 / 100 : ℝ) ≤ 60 / 100 - 3 * (2 * Real.pi * (1 : ℝ) / n) := by
        have : 3 * (2 * Real.pi * (1 : ℝ) / n) ≤ 1 / 100 := by
          rw [show 3 * (2 * Real.pi * (1 : ℝ) / n) = 6 * Real.pi / n by ring, div_le_iff₀ hn_pos]
          nlinarith only [hn_big, hpi_hi]
        linarith
      have hcos : Real.cos (60 / 100 - 3 * (2 * Real.pi * (1 : ℝ) / n)) ≤ 855 / 1000 := by
        have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num)
          (by linarith [show (0 : ℝ) < 3 * (2 * Real.pi * (1 : ℝ) / n) by positivity]) harg_ge
        have h2 : Real.cos (59 / 100) = Real.cos (Real.pi / 6) * Real.cos (59 / 100 - Real.pi / 6) -
            Real.sin (Real.pi / 6) * Real.sin (59 / 100 - Real.pi / 6) := by
          conv_lhs => rw [show (59 / 100 : ℝ) = Real.pi / 6 + (59 / 100 - Real.pi / 6) by ring, Real.cos_add]
        rw [Real.cos_pi_div_six, Real.sin_pi_div_six] at h2
        have hsq3 : Real.sqrt 3 ≤ 1.734 :=
          le_of_sq_le_sq_nn (Real.sqrt_nonneg 3) (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
        have hc_le : Real.cos (59 / 100 - Real.pi / 6) ≤ 1 := Real.cos_le_one _
        have hs_ge := sin_ge_half_mul (by linarith : 0 ≤ (59 / 100 : ℝ) - Real.pi / 6) (by linarith)
        nlinarith only [h1, h2, hsq3, hc_le, hs_ge, hpi_hi, Real.sqrt_nonneg 3]
      have hden := denom_pos hr0.le hr1 (60 / 100 - 3 * (2 * Real.pi * (1 : ℝ) / n))
      have hfp : (1 - r ^ 2) / (1 - 2 * r * Real.cos (60 / 100 - 3 * (2 * Real.pi * (1 : ℝ) / n)) + r ^ 2) ≤ 195 / 100 := by
        rw [div_le_iff₀ hden]
        have hc : 2 * r * Real.cos (60 / 100 - 3 * (2 * Real.pi * (1 : ℝ) / n)) ≤ 171 / 100 * r := by
          nlinarith only [hr0, hcos]
        nlinarith only [sq_nonneg (r - 56 / 100), hR2b3, hc]
      have h4sq : 4 * Real.sqrt ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * 600) ≤ 5 / 100 := by
        have hsq : (4 * Real.sqrt ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * 600)) ^ 2 ≤ (5 / 100 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity),
            show (4 : ℝ) ^ 2 * (2 * Real.pi * 1 ^ 2 / n * 600) = 19200 * Real.pi / n by ring,
            div_le_iff₀ hn_pos]; nlinarith only [hn_big, hpi_hi]
        exact le_of_sq_le_sq_nn (by positivity) (by norm_num) hsq
      linarith)
  simpa using hres

private lemma regime_R2b3_le {n : ℕ} (hn : 10 ^ 8 ≤ n)
    {r θ_m : ℝ} (hr_lo : 1 / 2 < r) (hR2b3 : r ≤ 3 / 4)
    (hθ_m : |θ_m| ≤ Real.pi / n)
    {m h₁ h₂ : ℂ} (hm : m = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)))
    (hseg₁' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₁ ∈ uCut n)
    (hseg₂' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₂ ∈ uCut n)
    (hh₁ : ‖h₁‖ ≤ 3 / (n : ℝ)) (hh₂ : ‖h₂‖ ≤ 3 / (n : ℝ)) :
    2304 * |cross h₁ h₂| ≤ 10 ^ 14 / (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hD1 := regime_R2b3_D1 hn hr_lo hR2b3 hθ_m hm hseg₁' hseg₂' hh₁ hh₂
  have hD2 := regime_R2b3_D2 hn hr_lo hR2b3 hθ_m hm hseg₁' hseg₂' hh₁ hh₂
  rcases hD1 with ⟨α₁, hα₁, hw₁⟩
  rcases hD2 with ⟨α₂, hα₂, hw₂⟩
  let v₁ := Complex.exp (Complex.I * ((α₁ + θ_m : ℝ) : ℂ)) - m
  let v₂ := Complex.exp (Complex.I * ((α₂ + θ_m : ℝ) : ℂ)) - m
  let e₁ := ((1 / ‖v₁‖ : ℝ) : ℂ) * v₁
  let e₂ := ((1 / ‖v₂‖ : ℝ) : ℂ) * v₂
  have hdet : (1 / 4000 : ℝ) ≤ |cross e₂ e₁| := by
    rw [cross_unit_rays_eq hm α₁ α₂, cross_two_rays_eq r α₁ α₂]
    have hgap : (5 / 100 : ℝ) ≤ α₁ - α₂ := by linarith [hα₁.1, hα₂.2]
    have hsin_gap : (1 / 80 : ℝ) ≤ Real.sin ((α₁ - α₂) / 2) := by
      linarith [sin_ge_half_mul (by linarith : 0 ≤ (α₁ - α₂) / 2) (by linarith [hα₁.2, hα₂.1])]
    have hcos1 : (1 / 2 : ℝ) ≤ Real.cos (α₁ / 2) := by
      have hsq : (α₁ / 2) ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := sq_le_sq' (by linarith [hα₁.1]) (by linarith [hα₁.2])
      linarith [one_sub_cos_le_half_sq (α₁ / 2)]
    have hcos2 : (1 / 2 : ℝ) ≤ Real.cos (α₂ / 2) := by
      have hsq : (α₂ / 2) ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := sq_le_sq' (by linarith [hα₂.1]) (by linarith [hα₂.2])
      linarith [one_sub_cos_le_half_sq (α₂ / 2)]
    have hsin1_nn : 0 ≤ Real.sin (α₁ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα₁.1]) (by linarith [hα₁.2])
    have hsin2_nn : 0 ≤ Real.sin (α₂ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα₂.1]) (by linarith [hα₂.2])
    have hnum : (1 / 1000 : ℝ) ≤ 2 * Real.sin ((α₁ - α₂) / 2) *
        ((1 - r) * Real.cos (α₁ / 2) * Real.cos (α₂ / 2) + (1 + r) * Real.sin (α₁ / 2) * Real.sin (α₂ / 2)) := by
      have h1a : (1 / 8 : ℝ) ≤ (1 - r) * Real.cos (α₁ / 2) := by nlinarith only [hR2b3, hcos1]
      have h1 : (1 / 16 : ℝ) ≤ (1 - r) * Real.cos (α₁ / 2) * Real.cos (α₂ / 2) := by nlinarith only [h1a, hcos2]
      have h2 : 0 ≤ (1 + r) * Real.sin (α₁ / 2) * Real.sin (α₂ / 2) := by positivity
      nlinarith only [hsin_gap, h1, h2]
    have hden_pos : 0 < ‖Complex.exp (Complex.I * (α₂ : ℂ)) - (r : ℂ)‖ *
        ‖Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ)‖ :=
      mul_pos (by linarith [(norm_exp_sub_r_bounds hr0 α₂).1]) (by linarith [(norm_exp_sub_r_bounds hr0 α₁).1])
    have hden_le : ‖Complex.exp (Complex.I * (α₂ : ℂ)) - (r : ℂ)‖ *
        ‖Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ)‖ ≤ 4 := by
      have h1 := (norm_exp_sub_r_bounds hr0 α₁).2
      have h2 := (norm_exp_sub_r_bounds hr0 α₂).2
      have h1_nn := norm_nonneg (Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ))
      have h2_nn := norm_nonneg (Complex.exp (Complex.I * (α₂ : ℂ)) - (r : ℂ))
      nlinarith only [h1, h2, h1_nn, h2_nn, hr1]
    have hnum_pos : 0 < 2 * Real.sin ((α₁ - α₂) / 2) *
        ((1 - r) * Real.cos (α₁ / 2) * Real.cos (α₂ / 2) + (1 + r) * Real.sin (α₁ / 2) * Real.sin (α₂ / 2)) :=
      lt_of_lt_of_le (by norm_num) hnum
    rw [abs_of_pos (div_pos hnum_pos hden_pos)]
    calc (1 / 4000 : ℝ) = (1 / 1000) / 4 := by norm_num
      _ ≤ _ := div_le_div₀ hnum_pos.le hnum hden_pos hden_le
  refine (area_le_of_two_dirs (by norm_num : (0 : ℝ) < 1 / 4000) hdet hw₂ hw₁).trans ?_
  have hsq : Real.sqrt ((2 * Real.pi / n) * 600) * Real.sqrt ((2 * Real.pi / n) * 600) =
      (1200 * Real.pi) / n := by
    rw [Real.mul_self_sqrt (by positivity)]; ring
  have heq : 4608 * ((9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi / n) * 600) * 2) *
      ((9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi / n) * 600) * 2) / (1 / 4000) =
      (4608 * 4000 * 81 * Real.pi ^ 2 / (n : ℝ) ^ 2) *
        (Real.sqrt ((2 * Real.pi / n) * 600) * Real.sqrt ((2 * Real.pi / n) * 600)) := by ring
  rw [heq, hsq, show (4608 * 4000 * 81 * Real.pi ^ 2 / (n : ℝ) ^ 2) * (1200 * Real.pi / n) =
    (4608 * 4000 * 81 * 1200 * Real.pi ^ 3) / (n : ℝ) ^ 3 by ring]
  exact div_le_div_of_nonneg_right (by have hpi3 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 3; linarith) (by positivity)
private lemma regime_R34_D1 {n : ℕ} (hn : 10 ^ 8 ≤ n)
    {r θ_m : ℝ} (hr_lo : 3 / 4 < r) (hr_hi : r < 1 - 100 / (n : ℝ))
    (hθ_m : |θ_m| ≤ Real.pi / n)
    {m h₁ h₂ : ℂ} (hm : m = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)))
    (hseg₁' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₁ ∈ uCut n)
    (hseg₂' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₂ ∈ uCut n)
    (hh₁ : ‖h₁‖ ≤ 3 / (n : ℝ)) (hh₂ : ‖h₂‖ ≤ 3 / (n : ℝ)) :
    let δ : ℝ := 1 - r
    ∃ α₁ ∈ Icc (11 / 10 * Real.sqrt δ) (45 / 10 * Real.sqrt δ),
      let v₁ := Complex.exp (Complex.I * ((α₁ + θ_m : ℝ) : ℂ)) - m
      let e₁ := ((1 / ‖v₁‖ : ℝ) : ℂ) * v₁
      |cross h₁ e₁| ≤ (9 * Real.pi / (2 * n)) *
        Real.sqrt ((2 * Real.pi / n) * (75 / Real.sqrt δ)) * (5 * Real.sqrt δ) ∧
      |cross h₂ e₁| ≤ (9 * Real.pi / (2 * n)) *
        Real.sqrt ((2 * Real.pi / n) * (75 / Real.sqrt δ)) * (5 * Real.sqrt δ) := by
  intro δ
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_big : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith [show (0 : ℝ) < 100 / n by positivity]
  have hδ_lo : 100 / (n : ℝ) < δ := by simp only [δ]; linarith
  have hδ_hi : δ < 1 / 4 := by simp only [δ]; linarith
  have hδ_pos : 0 < δ := lt_trans (by positivity) hδ_lo
  have hsd_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
  have hsd_hi : Real.sqrt δ < 1 / 2 := by
    have := Real.sqrt_lt_sqrt hδ_pos.le hδ_hi
    rwa [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hsd_lo : 10 / Real.sqrt (n : ℝ) < Real.sqrt δ := by
    have := Real.sqrt_lt_sqrt (by positivity) hδ_lo
    rw [Real.sqrt_div (by norm_num), show Real.sqrt 100 = 10 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
    exact this
  have hsqn_ge : (10 ^ 4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    calc (10 ^ 4 : ℝ) = Real.sqrt ((10 ^ 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith [hn_big])
  have hstep_le : 2 * Real.pi * (1 : ℝ) / n ≤ (1 / 1000) * Real.sqrt δ := by
    have h1 : 2 * Real.pi * (1 : ℝ) / n ≤ 7 / (n : ℝ) := by
      rw [mul_one]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have h2 : 7 / (n : ℝ) ≤ (1 / 1000) * (10 / Real.sqrt (n : ℝ)) := by
      rw [show (1 / 1000 : ℝ) * (10 / Real.sqrt (n : ℝ)) = 1 / (100 * Real.sqrt (n : ℝ)) by ring,
        div_le_div_iff₀ hn_pos (by positivity)]
      have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
      nlinarith only [hsqn, hsqn_ge]
    linarith
  have hLam_bd : (2 * Real.pi * (1 : ℝ) ^ 2 / n) * (75 / Real.sqrt δ) ≤ 50 / Real.sqrt (n : ℝ) := by
    have h1 : (2 * Real.pi * (1 : ℝ) ^ 2 / n) * (75 / Real.sqrt δ) =
        150 * Real.pi / ((n : ℝ) * Real.sqrt δ) := by ring
    rw [h1]
    have hden : 10 * Real.sqrt (n : ℝ) ≤ (n : ℝ) * Real.sqrt δ := by
      have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
      have hmul := mul_le_mul_of_nonneg_left hsd_lo.le hn_pos.le
      have : (n : ℝ) * (10 / Real.sqrt (n : ℝ)) = 10 * Real.sqrt (n : ℝ) := by
        field_simp [(Real.sqrt_pos.mpr hn_pos).ne']; linarith [hsqn]
      linarith
    calc 150 * Real.pi / ((n : ℝ) * Real.sqrt δ)
        ≤ 150 * Real.pi / (10 * Real.sqrt (n : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 15 * Real.pi / Real.sqrt (n : ℝ) := by ring
      _ ≤ 50 / Real.sqrt (n : ℝ) := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hres := dsd_interval_width hn hr0 hr1 hθ_m hm hseg₁' hseg₂' hh₁ hh₂ 1 le_rfl 1
    (a_lo := 11 / 10 * Real.sqrt δ) (a_hi := 45 / 10 * Real.sqrt δ)
    (pp_lo := 1 / (2000 * Real.sqrt δ)) (pp_hi := 75 / Real.sqrt δ)
    (dist_lo := 1 / 2 * Real.sqrt δ) (dist_hi := 5 * Real.sqrt δ)
    (by
      have h2pi : 2 * Real.pi * (1 : ℝ) / n = 2 * (Real.pi / n) := by ring
      linarith)
    (by linarith) (by push_cast; linarith) (by positivity)
    (by rw [div_le_div_iff₀ (by positivity) hsd_pos]; linarith)
    (by
      have h1 : 6 / (n : ℝ) ≤ 5 / Real.sqrt (n : ℝ) := by
        rw [div_le_div_iff₀ hn_pos (by positivity)]
        have hsqn := Real.mul_self_sqrt hn_pos.le; nlinarith only [hsqn, hsqn_ge]
      have h2 : 5 / Real.sqrt (n : ℝ) = 1 / 2 * (10 / Real.sqrt (n : ℝ)) := by ring
      linarith)
    (by linarith)
    (fun α hα => by
      unfold phasePhi''
      have h1mc_lo : 36 / 100 * δ ≤ 1 - Real.cos α := by
        have hc_le : Real.cos α ≤ Real.cos (11 / 10 * Real.sqrt δ) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [hα.2]) hα.1
        have h0 := one_sub_cos_ge_three_tenths_sq (x := 11 / 10 * Real.sqrt δ)
          (by positivity) (by linarith)
        rw [mul_pow, Real.sq_sqrt hδ_pos.le] at h0; linarith
      have hD_lo : 1 / 2 * δ ≤ 1 - 2 * r * Real.cos α + r ^ 2 := by
        have h1 : 1 - 2 * r * Real.cos α + r ^ 2 = δ ^ 2 + 2 * r * (1 - Real.cos α) := by
          simp only [δ]; ring
        rw [h1]; nlinarith only [hδ_pos, hr_lo, h1mc_lo]
      have hD_hi : 1 - 2 * r * Real.cos α + r ^ 2 ≤ 25 * δ := by
        have h1 : 1 - 2 * r * Real.cos α + r ^ 2 = δ ^ 2 + 2 * r * (1 - Real.cos α) := by
          simp only [δ]; ring
        have h2 := one_sub_cos_le_half_sq α
        have h3 : α ^ 2 ≤ (45 / 10 * Real.sqrt δ) ^ 2 :=
          sq_le_sq' (by linarith [hα.1]) hα.2
        rw [mul_pow, Real.sq_sqrt hδ_pos.le] at h3
        rw [h1]; nlinarith only [hδ_pos, hδ_hi, hr0, hr1, h2, h3]
      have hsin_lo : 1 / 2 * Real.sqrt δ ≤ Real.sin α := by
        by_cases hle : α ≤ Real.pi / 2
        · linarith [sin_ge_half_mul (by linarith [hα.1]) hle, hα.1]
        · rw [← Real.sin_pi_sub α]
          have h1 : Real.pi - α ≥ 3.14 - 2.25 := by linarith [hα.2]
          have := sin_ge_half_mul (by linarith : 0 ≤ Real.pi - α) (by linarith)
          linarith
      have hsin_hi : Real.sin α ≤ 45 / 10 * Real.sqrt δ :=
        (Real.sin_le (by linarith [hα.1])).trans hα.2
      have h1r2_lo : 7 / 4 * δ ≤ 1 - r ^ 2 := by
        have h1 : 1 - r ^ 2 = δ * (2 - δ) := by simp only [δ]; ring
        rw [h1]; nlinarith only [hδ_pos, hδ_hi]
      have h1r2_hi : 1 - r ^ 2 ≤ 2 * δ := by
        have h1 : 1 - r ^ 2 = δ * (2 - δ) := by simp only [δ]; ring
        rw [h1]; nlinarith only [hδ_pos]
      have hneg : -(-2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2) =
          2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by ring
      have hD2_pos : 0 < (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := sq_pos_of_pos (denom_pos hr0.le hr1 α)
      rw [hneg]; constructor
      · rw [div_le_div_iff₀ (by positivity) hD2_pos]
        have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ_pos.le
        have h2r : 21 / 8 * δ ≤ 2 * r * (1 - r ^ 2) := by nlinarith only [hr_lo, hδ_pos, h1r2_lo]
        have hnum : 2 * r * (1 - r ^ 2) * Real.sin α ≥ 1 * δ * Real.sqrt δ := by
          nlinarith only [h2r, hsin_lo, hδ_pos, hsd_pos]
        have hden2 : (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 ≤ 625 * δ ^ 2 := by
          nlinarith only [hD_lo, hD_hi, hδ_pos]
        have hmul : 1 * δ * Real.sqrt δ * (2000 * Real.sqrt δ) = 2000 * δ ^ 2 := by
          nlinarith only [hsq]
        have hmul2 : 1 * δ * Real.sqrt δ * (2000 * Real.sqrt δ) ≤
            2 * r * (1 - r ^ 2) * Real.sin α * (2000 * Real.sqrt δ) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
        nlinarith only [hden2, hmul, hmul2, hδ_pos]
      · rw [div_le_div_iff₀ hD2_pos hsd_pos]
        have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ_pos.le
        have h2r : 2 * r * (1 - r ^ 2) ≤ 4 * δ := by nlinarith only [hr0, hr1, hδ_pos, h1r2_hi, h1r2_lo]
        have hnum1 : 2 * r * (1 - r ^ 2) * Real.sin α ≤ 18 * δ * Real.sqrt δ := by
          nlinarith only [h2r, hsin_lo, hsin_hi, hδ_pos, hsd_pos]
        have hnum : 2 * r * (1 - r ^ 2) * Real.sin α * Real.sqrt δ ≤ 18 * δ ^ 2 := by
          have h1 : 18 * δ * Real.sqrt δ * Real.sqrt δ = 18 * δ ^ 2 := by nlinarith only [hsq]
          have h2 := mul_le_mul_of_nonneg_right hnum1 hsd_pos.le
          linarith
        have hden2 : 1 / 4 * δ ^ 2 ≤ (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by
          nlinarith only [hD_lo, hδ_pos]
        nlinarith only [hnum, hden2, hδ_pos])
    (fun α hα => by
      have hsq_eq := norm_exp_sub_r_sq r α
      have h1mc_lo : 36 / 100 * δ ≤ 1 - Real.cos α := by
        have hc_le := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [hα.2]) hα.1
        have h0 := one_sub_cos_ge_three_tenths_sq (x := 11 / 10 * Real.sqrt δ)
          (by positivity) (by linarith)
        rw [mul_pow, Real.sq_sqrt hδ_pos.le] at h0; linarith
      have hD_lo : 1 / 4 * δ ≤ 1 - 2 * r * Real.cos α + r ^ 2 := by
        have h1 : 1 - 2 * r * Real.cos α + r ^ 2 = δ ^ 2 + 2 * r * (1 - Real.cos α) := by simp only [δ]; ring
        rw [h1]; nlinarith only [hδ_pos, hr_lo, h1mc_lo]
      have hD_hi : 1 - 2 * r * Real.cos α + r ^ 2 ≤ 25 * δ := by
        have h1 : 1 - 2 * r * Real.cos α + r ^ 2 = δ ^ 2 + 2 * r * (1 - Real.cos α) := by simp only [δ]; ring
        have h2 := one_sub_cos_le_half_sq α
        have h3 : α ^ 2 ≤ (45 / 10 * Real.sqrt δ) ^ 2 := sq_le_sq' (by linarith [hα.1]) hα.2
        rw [mul_pow, Real.sq_sqrt hδ_pos.le] at h3; rw [h1]; nlinarith only [hδ_pos, hδ_hi, hr0, hr1, h2, h3]
      constructor
      · exact le_of_sq_le_sq_nn (by positivity) (norm_nonneg _)
          (by rw [mul_pow, Real.sq_sqrt hδ_pos.le, hsq_eq]; linarith)
      · exact le_of_sq_le_sq_nn (norm_nonneg _) (by positivity)
          (by rw [mul_pow, Real.sq_sqrt hδ_pos.le, hsq_eq]; linarith))
    (by
      push_cast
      have : 50 / Real.sqrt (n : ℝ) < 1 / 64 := by rw [div_lt_iff₀ (by positivity)]; linarith
      linarith)
    (by
      push_cast; unfold phasePhi'
      have harg_le : 11 / 10 * Real.sqrt δ + 2 * (2 * Real.pi * (1 : ℝ) / n) ≤ 12 / 10 * Real.sqrt δ := by
        linarith
      have h1mc : 1 - Real.cos (11 / 10 * Real.sqrt δ + 2 * (2 * Real.pi * (1 : ℝ) / n)) ≤ 72 / 100 * δ := by
        have h1 := one_sub_cos_le_half_sq (11 / 10 * Real.sqrt δ + 2 * (2 * Real.pi * (1 : ℝ) / n))
        have h2 : (11 / 10 * Real.sqrt δ + 2 * (2 * Real.pi * (1 : ℝ) / n)) ^ 2 ≤ (12 / 10 * Real.sqrt δ) ^ 2 :=
          sq_le_sq' (by linarith [show (0 : ℝ) ≤ 2 * (2 * Real.pi * (1 : ℝ) / n) by positivity]) harg_le
        rw [mul_pow, Real.sq_sqrt hδ_pos.le] at h2; linarith
      have hden := denom_pos hr0.le hr1 (11 / 10 * Real.sqrt δ + 2 * (2 * Real.pi * (1 : ℝ) / n))
      have hD_le : 1 - 2 * r * Real.cos (11 / 10 * Real.sqrt δ + 2 * (2 * Real.pi * (1 : ℝ) / n)) + r ^ 2 ≤ 1 - r ^ 2 := by
        have h1 : 1 - 2 * r * Real.cos (11 / 10 * Real.sqrt δ + 2 * (2 * Real.pi * (1 : ℝ) / n)) + r ^ 2 =
            δ ^ 2 + 2 * r * (1 - Real.cos (11 / 10 * Real.sqrt δ + 2 * (2 * Real.pi * (1 : ℝ) / n))) := by
          simp only [δ]; ring
        have h1r2 : 1 - r ^ 2 = δ * (2 - δ) := by simp only [δ]; ring
        rw [h1, h1r2]; nlinarith only [hδ_pos, hδ_hi, hr0, hr1, h1mc]
      have h1 : (1 : ℝ) ≤ (1 - r ^ 2) / (1 - 2 * r * Real.cos (11 / 10 * Real.sqrt δ + 2 * (2 * Real.pi * (1 : ℝ) / n)) + r ^ 2) :=
        (one_le_div hden).mpr hD_le
      linarith [Real.sqrt_nonneg ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * (75 / Real.sqrt δ))])
    (by
      push_cast; unfold phasePhi'
      have harg_ge : 44 / 10 * Real.sqrt δ ≤ 45 / 10 * Real.sqrt δ - 3 * (2 * Real.pi * (1 : ℝ) / n) := by
        linarith
      have h1mc : 242 / 100 * δ ≤ 1 - Real.cos (45 / 10 * Real.sqrt δ - 3 * (2 * Real.pi * (1 : ℝ) / n)) := by
        have hc_le := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
          (by linarith [show (0 : ℝ) < 3 * (2 * Real.pi * (1 : ℝ) / n) by positivity]) harg_ge
        have h0 := one_sub_cos_ge_eighth_sq (x := 44 / 10 * Real.sqrt δ) (by positivity) (by linarith)
        rw [mul_pow, Real.sq_sqrt hδ_pos.le] at h0; linarith
      have hden := denom_pos hr0.le hr1 (45 / 10 * Real.sqrt δ - 3 * (2 * Real.pi * (1 : ℝ) / n))
      have hD_ge : 36 / 10 * δ ≤ 1 - 2 * r * Real.cos (45 / 10 * Real.sqrt δ - 3 * (2 * Real.pi * (1 : ℝ) / n)) + r ^ 2 := by
        have h1 : 1 - 2 * r * Real.cos (45 / 10 * Real.sqrt δ - 3 * (2 * Real.pi * (1 : ℝ) / n)) + r ^ 2 =
            δ ^ 2 + 2 * r * (1 - Real.cos (45 / 10 * Real.sqrt δ - 3 * (2 * Real.pi * (1 : ℝ) / n))) := by
          simp only [δ]; ring
        rw [h1]; nlinarith only [hδ_pos, hr_lo, h1mc]
      have h1r2_hi : 1 - r ^ 2 ≤ 2 * δ := by
        have h1 : 1 - r ^ 2 = δ * (2 - δ) := by simp only [δ]; ring
        rw [h1]; nlinarith only [hδ_pos]
      have hfp : (1 - r ^ 2) / (1 - 2 * r * Real.cos (45 / 10 * Real.sqrt δ - 3 * (2 * Real.pi * (1 : ℝ) / n)) + r ^ 2) ≤ 6 / 10 := by
        rw [div_le_iff₀ hden]; linarith
      have h4sq : 4 * Real.sqrt ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * (75 / Real.sqrt δ)) ≤ 4 / 10 := by
        have hsq : (4 * Real.sqrt ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * (75 / Real.sqrt δ))) ^ 2 ≤ (4 / 10 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have h1 : 50 / Real.sqrt (n : ℝ) ≤ 50 / 10 ^ 4 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqn_ge
          linarith
        exact le_of_sq_le_sq_nn (by positivity) (by norm_num) hsq
      linarith)
  simpa using hres

private lemma regime_R3_D2 {n : ℕ} (hn : 10 ^ 8 ≤ n)
    {r θ_m : ℝ} (hr_lo : 3 / 4 < r) (hr_hi : r < 1 - 100 / (n : ℝ))
    (hR3 : 60 / Real.sqrt (n : ℝ) ≤ 1 - r)
    (hθ_m : |θ_m| ≤ Real.pi / n)
    {m h₁ h₂ : ℂ} (hm : m = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)))
    (hseg₁' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₁ ∈ uCut n)
    (hseg₂' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₂ ∈ uCut n)
    (hh₁ : ‖h₁‖ ≤ 3 / (n : ℝ)) (hh₂ : ‖h₂‖ ≤ 3 / (n : ℝ)) :
    let δ : ℝ := 1 - r
    ∃ α₂ ∈ Icc (3 / 10 * δ) (16 / 10 * δ),
      let v₂ := Complex.exp (Complex.I * ((α₂ + θ_m : ℝ) : ℂ)) - m
      let e₂ := ((1 / ‖v₂‖ : ℝ) : ℂ) * v₂
      |cross h₁ e₂| ≤ (9 * Real.pi / (2 * n)) *
        Real.sqrt ((2 * Real.pi / n) * (7 / δ ^ 2)) * (3 * δ) ∧
      |cross h₂ e₂| ≤ (9 * Real.pi / (2 * n)) *
        Real.sqrt ((2 * Real.pi / n) * (7 / δ ^ 2)) * (3 * δ) := by
  intro δ
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_big : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith [show (0 : ℝ) < 100 / n by positivity]
  have hδ_lo : 100 / (n : ℝ) < δ := by simp only [δ]; linarith
  have hδ_hi : δ < 1 / 4 := by simp only [δ]; linarith
  have hδ_pos : 0 < δ := lt_trans (by positivity) hδ_lo
  have hsqn_ge : (10 ^ 4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    calc (10 ^ 4 : ℝ) = Real.sqrt ((10 ^ 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith [hn_big])
  let m_int : ℤ := ⌊phasePhi' r (1 / 2 * δ)⌋
  have hR3' : 60 / Real.sqrt (n : ℝ) ≤ δ := hR3
  have hstep_le : 2 * Real.pi * (1 : ℝ) / n ≤ (1 / 1000) * δ := by
    have h1 : 2 * Real.pi * (1 : ℝ) / n ≤ 7 / (n : ℝ) := by
      rw [mul_one]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have h2 : 7 / (n : ℝ) ≤ (1 / 1000) * (60 / Real.sqrt (n : ℝ)) := by
      rw [show (1 / 1000 : ℝ) * (60 / Real.sqrt (n : ℝ)) = 6 / (100 * Real.sqrt (n : ℝ)) by ring,
        div_le_div_iff₀ hn_pos (by positivity)]
      have hsqn := Real.mul_self_sqrt hn_pos.le; nlinarith only [hsqn, hsqn_ge]
    linarith
  have hLam_bd : (2 * Real.pi * (1 : ℝ) ^ 2 / n) * (7 / δ ^ 2) ≤ 45 / 3600 := by
    have hnd : 3600 ≤ (n : ℝ) * δ ^ 2 := by
      have h1 : (60 / Real.sqrt (n : ℝ)) ^ 2 ≤ δ ^ 2 :=
        sq_le_sq' (by linarith [show (0 : ℝ) < 60 / Real.sqrt (n : ℝ) by positivity]) hR3'
      rw [div_pow, Real.sq_sqrt hn_pos.le] at h1
      have h2 := (div_le_iff₀ hn_pos).mp h1; nlinarith only [h2]
    calc (2 * Real.pi * (1 : ℝ) ^ 2 / n) * (7 / δ ^ 2)
        = 14 * Real.pi / ((n : ℝ) * δ ^ 2) := by ring
      _ ≤ 14 * Real.pi / 3600 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hnd
      _ ≤ 45 / 3600 := div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hres := dsd_interval_width hn hr0 hr1 hθ_m hm hseg₁' hseg₂' hh₁ hh₂ 1 le_rfl m_int
    (a_lo := 3 / 10 * δ) (a_hi := 16 / 10 * δ)
    (pp_lo := 1 / (100 * δ ^ 2)) (pp_hi := 7 / δ ^ 2)
    (dist_lo := δ) (dist_hi := 3 * δ)
    (by
      have h2pi : 2 * Real.pi * (1 : ℝ) / n = 2 * (Real.pi / n) := by ring
      linarith)
    (by linarith) (by push_cast; linarith) (by positivity)
    (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hδ_pos])
    (by
      have h6 : 6 / (n : ℝ) = 6 / 100 * (100 / (n : ℝ)) := by ring
      linarith)
    (by linarith)
    (fun α hα => by
      unfold phasePhi''
      have hD_lo : δ ^ 2 ≤ 1 - 2 * r * Real.cos α + r ^ 2 := by
        have h1 : 1 - 2 * r * Real.cos α + r ^ 2 = δ ^ 2 + 2 * r * (1 - Real.cos α) := by simp only [δ]; ring
        have hc := Real.cos_le_one α
        rw [h1]; nlinarith only [hr0, hc]
      have hD_hi : 1 - 2 * r * Real.cos α + r ^ 2 ≤ 4 * δ ^ 2 := by
        have h1 : 1 - 2 * r * Real.cos α + r ^ 2 = δ ^ 2 + 2 * r * (1 - Real.cos α) := by simp only [δ]; ring
        have h2 := one_sub_cos_le_half_sq α
        have h3 : α ^ 2 ≤ (16 / 10 * δ) ^ 2 := sq_le_sq' (by linarith [hα.1]) hα.2
        rw [h1]; nlinarith only [hδ_pos, hr0, hr1, h2, h3]
      have hsin_lo : 1 / 10 * δ ≤ Real.sin α := by
        linarith [sin_ge_half_mul (x := α) (by linarith [hα.1]) (by linarith [hα.2]), hα.1]
      have hsin_hi : Real.sin α ≤ 16 / 10 * δ := (Real.sin_le (by linarith [hα.1])).trans hα.2
      have h1r2_lo : 7 / 4 * δ ≤ 1 - r ^ 2 := by
        have h1 : 1 - r ^ 2 = δ * (2 - δ) := by simp only [δ]; ring
        rw [h1]; nlinarith only [hδ_pos, hδ_hi]
      have h1r2_hi : 1 - r ^ 2 ≤ 2 * δ := by
        have h1 : 1 - r ^ 2 = δ * (2 - δ) := by simp only [δ]; ring
        rw [h1]; nlinarith only [hδ_pos]
      have hneg : -(-2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2) =
          2 * r * (1 - r ^ 2) * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by ring
      have hD2_pos : 0 < (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := sq_pos_of_pos (denom_pos hr0.le hr1 α)
      rw [hneg]; constructor
      · rw [div_le_div_iff₀ (by positivity) hD2_pos]
        have h2r : 21 / 8 * δ ≤ 2 * r * (1 - r ^ 2) := by nlinarith only [hr_lo, hδ_pos, h1r2_lo]
        have hnum : 2 * r * (1 - r ^ 2) * Real.sin α ≥ 1 / 5 * δ ^ 2 := by
          nlinarith only [h2r, hsin_lo, hδ_pos]
        have hden2 : (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 ≤ 16 * δ ^ 4 := by
          nlinarith only [hD_lo, hD_hi, hδ_pos]
        have hmul := mul_le_mul_of_nonneg_right hnum (show 0 ≤ 100 * δ ^ 2 by positivity)
        nlinarith only [hden2, hmul, hδ_pos]
      · rw [div_le_div_iff₀ hD2_pos (by positivity)]
        have h2r : 2 * r * (1 - r ^ 2) ≤ 4 * δ := by nlinarith only [hr0, hr1, hδ_pos, h1r2_hi, h1r2_lo]
        have hnum : 2 * r * (1 - r ^ 2) * Real.sin α ≤ 7 * δ ^ 2 := by
          nlinarith only [h2r, hsin_lo, hsin_hi, hδ_pos]
        have hden2 : δ ^ 4 ≤ (1 - 2 * r * Real.cos α + r ^ 2) ^ 2 := by
          nlinarith only [hD_lo, hδ_pos]
        have hmul := mul_le_mul_of_nonneg_right hnum (show 0 ≤ δ ^ 2 by positivity)
        nlinarith only [hden2, hmul, hδ_pos])
    (fun α hα => by
      have hsq_eq := norm_exp_sub_r_sq r α
      have hD_lo : δ ^ 2 ≤ 1 - 2 * r * Real.cos α + r ^ 2 := by
        have h1 : 1 - 2 * r * Real.cos α + r ^ 2 = δ ^ 2 + 2 * r * (1 - Real.cos α) := by simp only [δ]; ring
        have hc := Real.cos_le_one α
        rw [h1]; nlinarith only [hr0, hc]
      have hD_hi : 1 - 2 * r * Real.cos α + r ^ 2 ≤ 9 * δ ^ 2 := by
        have h1 : 1 - 2 * r * Real.cos α + r ^ 2 = δ ^ 2 + 2 * r * (1 - Real.cos α) := by simp only [δ]; ring
        have h2 := one_sub_cos_le_half_sq α
        have h3 : α ^ 2 ≤ (16 / 10 * δ) ^ 2 := sq_le_sq' (by linarith [hα.1]) hα.2
        rw [h1]; nlinarith only [hδ_pos, hr0, hr1, h2, h3]
      constructor
      · exact le_of_sq_le_sq_nn hδ_pos.le (norm_nonneg _) (by rw [hsq_eq]; exact hD_lo)
      · exact le_of_sq_le_sq_nn (norm_nonneg _) (by positivity) (by rw [hsq_eq]; nlinarith only [hD_hi]))
    (by push_cast; linarith)
    (by
      push_cast
      have harg_le : 3 / 10 * δ + 2 * (2 * Real.pi * (1 : ℝ) / n) ≤ 1 / 2 * δ := by linarith
      have hcos_ge : Real.cos (1 / 2 * δ) ≤ Real.cos (3 / 10 * δ + 2 * (2 * Real.pi * (1 : ℝ) / n)) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) harg_le
      have hfp_ge : phasePhi' r (1 / 2 * δ) ≤ phasePhi' r (3 / 10 * δ + 2 * (2 * Real.pi * (1 : ℝ) / n)) := by
        unfold phasePhi'
        exact div_le_div_of_nonneg_left (by nlinarith only [hr0, hr1])
          (denom_pos hr0.le hr1 _) (by nlinarith only [hr0, hcos_ge])
      have hm_le : (m_int : ℝ) ≤ phasePhi' r (1 / 2 * δ) := Int.floor_le _
      have hsq := Real.sqrt_nonneg ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * (7 / δ ^ 2))
      linarith)
    (by
      push_cast
      have hfp05 : 14 / (10 * δ) ≤ phasePhi' r (1 / 2 * δ) := by
        unfold phasePhi'
        have h1mc := one_sub_cos_le_half_sq (1 / 2 * δ)
        have hD : 1 - 2 * r * Real.cos (1 / 2 * δ) + r ^ 2 ≤ 125 / 100 * δ ^ 2 := by
          have h1 : 1 - 2 * r * Real.cos (1 / 2 * δ) + r ^ 2 = δ ^ 2 + 2 * r * (1 - Real.cos (1 / 2 * δ)) := by
            simp only [δ]; ring
          rw [h1]; nlinarith only [hr0, hr1, h1mc]
        have h1r2 : 7 / 4 * δ ≤ 1 - r ^ 2 := by
          have h1 : 1 - r ^ 2 = δ * (2 - δ) := by simp only [δ]; ring
          rw [h1]; nlinarith only [hδ_pos, hδ_hi]
        rw [div_le_div_iff₀ (by positivity) (denom_pos hr0.le hr1 _)]
        nlinarith only [hD, h1r2, hδ_pos]
      have harg_ge : 159 / 100 * δ ≤ 16 / 10 * δ - 3 * (2 * Real.pi * (1 : ℝ) / n) := by linarith
      have hfp16 : phasePhi' r (16 / 10 * δ - 3 * (2 * Real.pi * (1 : ℝ) / n)) ≤ 94 / (100 * δ) := by
        unfold phasePhi'
        have h1mc : 3 / 10 * (159 / 100 * δ) ^ 2 ≤ 1 - Real.cos (16 / 10 * δ - 3 * (2 * Real.pi * (1 : ℝ) / n)) := by
          have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
            (by linarith [show (0 : ℝ) < 3 * (2 * Real.pi * (1 : ℝ) / n) by positivity]) harg_ge
          have h0 := one_sub_cos_ge_three_tenths_sq (x := 159 / 100 * δ) (by positivity) (by linarith)
          linarith
        have hD : 213 / 100 * δ ^ 2 ≤ 1 - 2 * r * Real.cos (16 / 10 * δ - 3 * (2 * Real.pi * (1 : ℝ) / n)) + r ^ 2 := by
          have h1 : 1 - 2 * r * Real.cos (16 / 10 * δ - 3 * (2 * Real.pi * (1 : ℝ) / n)) + r ^ 2 =
              δ ^ 2 + 2 * r * (1 - Real.cos (16 / 10 * δ - 3 * (2 * Real.pi * (1 : ℝ) / n))) := by
            simp only [δ]; ring
          have hmul : 2 * (3 / 4 : ℝ) * (3 / 10 * (159 / 100 * δ) ^ 2) ≤
              2 * r * (1 - Real.cos (16 / 10 * δ - 3 * (2 * Real.pi * (1 : ℝ) / n))) :=
            mul_le_mul (by linarith) h1mc (by positivity) (by positivity)
          have hval : 2 * (3 / 4 : ℝ) * (3 / 10 * (159 / 100 * δ) ^ 2) = 1137645 / 1000000 * δ ^ 2 := by ring
          rw [h1]; nlinarith only [hmul, hval, hδ_pos]
        have h1r2 : 1 - r ^ 2 ≤ 2 * δ := by
          have h1 : 1 - r ^ 2 = δ * (2 - δ) := by simp only [δ]; ring
          rw [h1]; nlinarith only [hδ_pos]
        rw [div_le_div_iff₀ (denom_pos hr0.le hr1 _) (by positivity)]
        nlinarith only [hD, h1r2, hδ_pos]
      have hm_gt : phasePhi' r (1 / 2 * δ) - 1 < (m_int : ℝ) := Int.sub_one_lt_floor _
      have h4sq : 4 * Real.sqrt ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * (7 / δ ^ 2)) ≤ 1 / 2 := by
        have hsq : (4 * Real.sqrt ((2 * Real.pi * (1 : ℝ) ^ 2 / n) * (7 / δ ^ 2))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
        exact le_of_sq_le_sq_nn (by positivity) (by norm_num) hsq
      have hgap_inv : (184 / 100 : ℝ) ≤ 14 / (10 * δ) - 94 / (100 * δ) := by
        have : 14 / (10 * δ) - 94 / (100 * δ) = 46 / (100 * δ) := by ring
        rw [this, le_div_iff₀ (by positivity)]; linarith
      linarith)
  simpa using hres

private lemma regime_R3_le {n : ℕ} (hn : 10 ^ 8 ≤ n)
    {r θ_m : ℝ} (hr_lo : 3 / 4 < r) (hr_hi : r < 1 - 100 / (n : ℝ))
    (hR3 : 60 / Real.sqrt (n : ℝ) ≤ 1 - r)
    (hθ_m : |θ_m| ≤ Real.pi / n)
    {m h₁ h₂ : ℂ} (hm : m = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)))
    (hseg₁' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₁ ∈ uCut n)
    (hseg₂' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₂ ∈ uCut n)
    (hh₁ : ‖h₁‖ ≤ 3 / (n : ℝ)) (hh₂ : ‖h₂‖ ≤ 3 / (n : ℝ)) :
    2304 * |cross h₁ h₂| ≤ 10 ^ 14 / (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith [show (0 : ℝ) < 100 / n by positivity]
  let δ : ℝ := 1 - r
  have hδ_lo : 100 / (n : ℝ) < δ := by simp only [δ]; linarith
  have hδ_hi : δ < 1 / 4 := by simp only [δ]; linarith
  have hδ_pos : 0 < δ := lt_trans (by positivity) hδ_lo
  have hsd_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
  have hsd_hi : Real.sqrt δ < 1 / 2 := by
    have := Real.sqrt_lt_sqrt hδ_pos.le hδ_hi
    rwa [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hD1_shared := regime_R34_D1 hn hr_lo hr_hi hθ_m hm hseg₁' hseg₂' hh₁ hh₂
  have hD2 := regime_R3_D2 hn hr_lo hr_hi hR3 hθ_m hm hseg₁' hseg₂' hh₁ hh₂
  rcases hD1_shared with ⟨α₁, hα₁, hw₁⟩
  rcases hD2 with ⟨α₂, hα₂, hw₂⟩
  change α₁ ∈ Icc (11 / 10 * Real.sqrt δ) (45 / 10 * Real.sqrt δ) at hα₁
  change α₂ ∈ Icc (3 / 10 * δ) (16 / 10 * δ) at hα₂
  let v₁ := Complex.exp (Complex.I * ((α₁ + θ_m : ℝ) : ℂ)) - m
  let v₂ := Complex.exp (Complex.I * ((α₂ + θ_m : ℝ) : ℂ)) - m
  let e₁ := ((1 / ‖v₁‖ : ℝ) : ℂ) * v₁
  let e₂ := ((1 / ‖v₂‖ : ℝ) : ℂ) * v₂
  have hdet : (1 / 1000 : ℝ) ≤ |cross e₂ e₁| := by
    rw [cross_unit_rays_eq hm α₁ α₂, cross_two_rays_eq r α₁ α₂]
    have hgap : 3 / 10 * Real.sqrt δ ≤ α₁ - α₂ := by
      have h16 : 16 / 10 * δ ≤ 8 / 10 * Real.sqrt δ := by
        have h1 : δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ_pos.le).symm
        nlinarith only [h1, hsd_pos, hsd_hi]
      linarith [hα₁.1, hα₂.2]
    have hsin_gap : 3 / 40 * Real.sqrt δ ≤ Real.sin ((α₁ - α₂) / 2) := by
      have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      linarith [sin_ge_half_mul (by linarith : 0 ≤ (α₁ - α₂) / 2) (by linarith [hα₁.2, hα₂.1])]
    have hcos1 : (1 / 3 : ℝ) ≤ Real.cos (α₁ / 2) := by
      have hsq1 : (α₁ / 2) ^ 2 ≤ (45 / 40 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [hα₁.1, hsd_pos]) (by linarith [hα₁.2, hsd_hi])
      linarith [one_sub_cos_le_half_sq (α₁ / 2)]
    have hcos2 : (1 / 2 : ℝ) ≤ Real.cos (α₂ / 2) := by
      have hsq2 : (α₂ / 2) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [hα₂.1, hδ_pos]) (by linarith [hα₂.2, hδ_hi])
      linarith [one_sub_cos_le_half_sq (α₂ / 2)]
    have hsin1_nn : 0 ≤ Real.sin (α₁ / 2) := by
      have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα₁.1]) (by linarith [hα₁.2, hsd_hi])
    have hsin2_nn : 0 ≤ Real.sin (α₂ / 2) := by
      have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα₂.1]) (by linarith [hα₂.2, hδ_hi])
    have hnum : 1 / 50 * (δ * Real.sqrt δ) ≤ 2 * Real.sin ((α₁ - α₂) / 2) *
        ((1 - r) * Real.cos (α₁ / 2) * Real.cos (α₂ / 2) + (1 + r) * Real.sin (α₁ / 2) * Real.sin (α₂ / 2)) := by
      have h1 : 1 / 6 * δ ≤ (1 - r) * Real.cos (α₁ / 2) * Real.cos (α₂ / 2) := by
        have hδeq : 1 - r = δ := rfl
        have h1a : 1 / 3 * δ ≤ (1 - r) * Real.cos (α₁ / 2) := by nlinarith only [hδeq, hδ_pos, hcos1]
        nlinarith only [h1a, hcos2, hδ_pos]
      have h2 : 0 ≤ (1 + r) * Real.sin (α₁ / 2) * Real.sin (α₂ / 2) := by positivity
      nlinarith only [hsin_gap, h1, h2, hδ_pos, hsd_pos]
    have hden_pos : 0 < ‖Complex.exp (Complex.I * (α₂ : ℂ)) - (r : ℂ)‖ *
        ‖Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ)‖ :=
      mul_pos (by linarith [(norm_exp_sub_r_bounds hr0 α₂).1]) (by linarith [(norm_exp_sub_r_bounds hr0 α₁).1])
    have hden_le : ‖Complex.exp (Complex.I * (α₂ : ℂ)) - (r : ℂ)‖ *
        ‖Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ)‖ ≤ 15 * (δ * Real.sqrt δ) := by
      have h1 : ‖Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ)‖ ≤ 5 * Real.sqrt δ := by
        refine le_of_sq_le_sq_nn (norm_nonneg _) (by positivity) ?_
        rw [norm_exp_sub_r_sq r α₁, mul_pow, Real.sq_sqrt hδ_pos.le]
        have h2 := one_sub_cos_le_half_sq α₁
        have h3 : α₁ ^ 2 ≤ (45 / 10 * Real.sqrt δ) ^ 2 := sq_le_sq' (by linarith [hα₁.1]) hα₁.2
        rw [mul_pow, Real.sq_sqrt hδ_pos.le] at h3
        have h4 : 1 - 2 * r * Real.cos α₁ + r ^ 2 = δ ^ 2 + 2 * r * (1 - Real.cos α₁) := by simp only [δ]; ring
        rw [h4]; nlinarith only [hδ_pos, hδ_hi, hr0, hr1, h2, h3]
      have h2 : ‖Complex.exp (Complex.I * (α₂ : ℂ)) - (r : ℂ)‖ ≤ 3 * δ := by
        refine le_of_sq_le_sq_nn (norm_nonneg _) (by positivity) ?_
        rw [norm_exp_sub_r_sq r α₂]
        have h2' := one_sub_cos_le_half_sq α₂
        have h3 : α₂ ^ 2 ≤ (16 / 10 * δ) ^ 2 := sq_le_sq' (by linarith [hα₂.1]) hα₂.2
        have h4 : 1 - 2 * r * Real.cos α₂ + r ^ 2 = δ ^ 2 + 2 * r * (1 - Real.cos α₂) := by simp only [δ]; ring
        rw [h4]; nlinarith only [hδ_pos, hr0, hr1, h2', h3]
      have hmul := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      linarith
    have hnum_pos : 0 < 2 * Real.sin ((α₁ - α₂) / 2) *
        ((1 - r) * Real.cos (α₁ / 2) * Real.cos (α₂ / 2) + (1 + r) * Real.sin (α₁ / 2) * Real.sin (α₂ / 2)) :=
      lt_of_lt_of_le (by positivity) hnum
    rw [abs_of_pos (div_pos hnum_pos hden_pos)]
    calc (1 / 1000 : ℝ) ≤ (1 / 50 * (δ * Real.sqrt δ)) / (15 * (δ * Real.sqrt δ)) := by
          have hds : δ * Real.sqrt δ ≠ 0 := by positivity
          rw [show (1 / 50 * (δ * Real.sqrt δ)) / (15 * (δ * Real.sqrt δ)) = 1 / 750 by field_simp [hds]; ring]
          norm_num
      _ ≤ _ := div_le_div₀ hnum_pos.le hnum hden_pos hden_le
  refine (area_le_of_two_dirs (by norm_num : (0 : ℝ) < 1 / 1000) hdet hw₂ hw₁).trans ?_
  have hsq_prod : Real.sqrt ((2 * Real.pi / n) * (7 / δ ^ 2)) * (3 * δ) *
      (Real.sqrt ((2 * Real.pi / n) * (75 / Real.sqrt δ)) * (5 * Real.sqrt δ)) ≤
      800 * Real.pi / n := by
    have h1 : Real.sqrt ((2 * Real.pi / n) * (7 / δ ^ 2)) * δ = Real.sqrt (14 * Real.pi / n) := by
      conv_lhs => rhs; rw [← Real.sqrt_sq hδ_pos.le]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hδ_pos.ne']; ring
    have h2 : Real.sqrt ((2 * Real.pi / n) * (75 / Real.sqrt δ)) * Real.sqrt δ ≤
        Real.sqrt (150 * Real.pi / n) := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      have h150 : (2 * Real.pi / n) * (75 / Real.sqrt δ) * δ = (150 * Real.pi / n) * Real.sqrt δ := by
        have hsq := Real.mul_self_sqrt hδ_pos.le
        field_simp [hsd_pos.ne']; linarith [hsq]
      rw [h150]; nlinarith only [hsd_hi, show (0 : ℝ) ≤ 150 * Real.pi / n by positivity]
    have h3 : Real.sqrt (14 * Real.pi / n) * Real.sqrt (150 * Real.pi / n) ≤ 50 * Real.pi / n := by
      rw [← Real.sqrt_mul (by positivity)]
      have hle : (14 * Real.pi / n) * (150 * Real.pi / n) ≤ (50 * Real.pi / n) ^ 2 := by
        have h1' : (14 * Real.pi / (n : ℝ)) * (150 * Real.pi / n) = 2100 * (Real.pi / n) ^ 2 := by ring
        have h2' : (50 * Real.pi / (n : ℝ)) ^ 2 = 2500 * (Real.pi / n) ^ 2 := by ring
        linarith [sq_nonneg (Real.pi / (n : ℝ))]
      exact (Real.sqrt_le_sqrt hle).trans (le_of_eq (Real.sqrt_sq (by positivity)))
    have hl : Real.sqrt ((2 * Real.pi / n) * (7 / δ ^ 2)) * (3 * δ) *
        (Real.sqrt ((2 * Real.pi / n) * (75 / Real.sqrt δ)) * (5 * Real.sqrt δ)) =
        15 * (Real.sqrt ((2 * Real.pi / n) * (7 / δ ^ 2)) * δ) *
          (Real.sqrt ((2 * Real.pi / n) * (75 / Real.sqrt δ)) * Real.sqrt δ) := by ring
    rw [hl, h1]
    calc 15 * Real.sqrt (14 * Real.pi / n) *
          (Real.sqrt ((2 * Real.pi / n) * (75 / Real.sqrt δ)) * Real.sqrt δ)
        ≤ 15 * Real.sqrt (14 * Real.pi / n) * Real.sqrt (150 * Real.pi / n) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 15 * (Real.sqrt (14 * Real.pi / n) * Real.sqrt (150 * Real.pi / n)) := by ring
      _ ≤ 15 * (50 * Real.pi / n) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ ≤ 800 * Real.pi / n := by
          have h1' : 15 * (50 * Real.pi / (n : ℝ)) = 750 * (Real.pi / n) := by ring
          have h2' : 800 * Real.pi / (n : ℝ) = 800 * (Real.pi / n) := by ring
          linarith [show (0 : ℝ) < Real.pi / n by positivity]
  have heq : 4608 * ((9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi / n) * (7 / δ ^ 2)) * (3 * δ)) *
      ((9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi / n) * (75 / Real.sqrt δ)) * (5 * Real.sqrt δ)) / (1 / 1000) =
      (4608 * 1000 * 81 * Real.pi ^ 2 / (4 * (n : ℝ) ^ 2)) *
        (Real.sqrt ((2 * Real.pi / n) * (7 / δ ^ 2)) * (3 * δ) *
         (Real.sqrt ((2 * Real.pi / n) * (75 / Real.sqrt δ)) * (5 * Real.sqrt δ))) := by ring
  rw [heq]
  calc _ ≤ (4608 * 1000 * 81 * Real.pi ^ 2 / (4 * (n : ℝ) ^ 2)) * (800 * Real.pi / n) :=
        mul_le_mul_of_nonneg_left hsq_prod (by positivity)
    _ = (4608 * 1000 * 81 * 200 * Real.pi ^ 3) / (n : ℝ) ^ 3 := by ring
    _ ≤ 10 ^ 14 / (n : ℝ) ^ 3 := div_le_div_of_nonneg_right
        (by nlinarith [pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 3]) (by positivity)

private lemma regime_R4_le {n : ℕ} (hn : 10 ^ 8 ≤ n) {x : ℂ} (hx : x ∈ uCut n)
    {r θ_m : ℝ} (hr_lo : 3 / 4 < r) (hr_hi : r < 1 - 100 / (n : ℝ))
    (hR4 : 1 - r < 60 / Real.sqrt (n : ℝ))
    (hθ_m : |θ_m| ≤ Real.pi / n)
    {m h₁ h₂ : ℂ} (hm : m = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)))
    (hm_cell : m ∈ uCell n x)
    (hseg₁ : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₁ ∈ uCell n x)
    (hseg₂ : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₂ ∈ uCell n x)
    (hh₁ : ‖h₁‖ ≤ 3 / (n : ℝ)) (hh₂ : ‖h₂‖ ≤ 3 / (n : ℝ)) :
    2304 * |cross h₁ h₂| ≤ 10 ^ 14 / (n : ℝ) ^ 3 := by
  have hcell_sub := uCell_subset_uCut (by omega) hx
  have hseg₁' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₁ ∈ uCut n := fun t ht => hcell_sub (hseg₁ t ht)
  have hseg₂' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₂ ∈ uCut n := fun t ht => hcell_sub (hseg₂ t ht)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_big : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith [show (0 : ℝ) < 100 / n by positivity]
  have hθ_unit : ‖Complex.exp (Complex.I * (θ_m : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  let δ : ℝ := 1 - r
  have hδ_lo : 100 / (n : ℝ) < δ := by simp only [δ]; linarith
  have hδ_hi : δ < 1 / 4 := by simp only [δ]; linarith
  have hδ_pos : 0 < δ := lt_trans (by positivity) hδ_lo
  have hsd_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
  have hsd_hi : Real.sqrt δ < 1 / 2 := by
    have := Real.sqrt_lt_sqrt hδ_pos.le hδ_hi
    rwa [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hsd_lo : 10 / Real.sqrt (n : ℝ) < Real.sqrt δ := by
    have := Real.sqrt_lt_sqrt (by positivity) hδ_lo
    rw [Real.sqrt_div (by norm_num), show Real.sqrt 100 = 10 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
    exact this
  have hsqn_ge : (10 ^ 4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    calc (10 ^ 4 : ℝ) = Real.sqrt ((10 ^ 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith [hn_big])
  have hD1_shared := regime_R34_D1 hn hr_lo hr_hi hθ_m hm hseg₁' hseg₂' hh₁ hh₂
  rcases hD1_shared with ⟨α₁, hα₁, hw₁⟩
  let v₁ := Complex.exp (Complex.I * ((α₁ + θ_m : ℝ) : ℂ)) - m
  let e₁ := ((1 / ‖v₁‖ : ℝ) : ℂ) * v₁
  let v₂ : ℂ := 1 - m
  have hv2_lo : δ ≤ ‖v₂‖ := by
    have h1 : 1 - ‖m‖ ≤ ‖v₂‖ := by simpa [v₂] using norm_sub_norm_le (1 : ℂ) m
    have hm_norm : ‖m‖ = r := by
      rw [hm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hθ_unit, mul_one]
    rw [hm_norm] at h1; exact h1
  have hv2_pos : 0 < ‖v₂‖ := lt_of_lt_of_le hδ_pos hv2_lo
  have hm_re : m.re = r * Real.cos θ_m := by
    rw [hm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_comm Complex.I, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hm_im : m.im = r * Real.sin θ_m := by
    rw [hm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_comm Complex.I, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hv2_re_lo : δ ≤ v₂.re := by
    have h1 : v₂.re = 1 - m.re := by simp [v₂]
    have hc := Real.cos_le_one θ_m
    rw [h1, hm_re]; simp only [δ]; nlinarith only [hr0, hc]
  have hv2_im_hi : |v₂.im| ≤ Real.pi / n := by
    have : v₂.im = -m.im := by simp [v₂]
    rw [this, abs_neg, hm_im, abs_mul, abs_of_pos hr0]
    calc r * |Real.sin θ_m| ≤ 1 * |θ_m| := mul_le_mul hr1.le Real.abs_sin_le_abs (abs_nonneg _) zero_le_one
      _ ≤ Real.pi / n := by linarith
  have hv2_hi : ‖v₂‖ ≤ 2 * δ := by
    have h1 : ‖v₂‖ ≤ |v₂.re| + |v₂.im| := by
      refine le_of_sq_le_sq_nn (norm_nonneg v₂) (by positivity) ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith only [sq_abs v₂.re, sq_abs v₂.im, abs_nonneg v₂.re, abs_nonneg v₂.im]
    have hv2re_hi : v₂.re ≤ 11 / 10 * δ := by
      have hcos := one_sub_cos_le_half_sq θ_m
      have hθ2 : θ_m ^ 2 ≤ (Real.pi / n) ^ 2 := by
        nlinarith only [hθ_m, sq_abs θ_m, abs_nonneg θ_m]
      have hsmall : θ_m ^ 2 / 2 ≤ 1 / 10 * δ := by
        have h10a : (Real.pi / n) ^ 2 / 2 ≤ 10 / (n : ℝ) ^ 2 := by
          rw [show (Real.pi / n) ^ 2 / 2 = (Real.pi ^ 2 / 2) / (n : ℝ) ^ 2 by ring]
          exact div_le_div_of_nonneg_right (by nlinarith only [hpi_hi, Real.pi_pos]) (by positivity)
        have h10b : 10 / (n : ℝ) ^ 2 ≤ 10 / (n : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hn_pos (by nlinarith only [hn_big])
        have h10c : 10 / (n : ℝ) = 1 / 10 * (100 / (n : ℝ)) := by ring
        linarith
      have hre_eq : v₂.re = δ + r * (1 - Real.cos θ_m) := by simp only [v₂, Complex.sub_re, Complex.one_re, hm_re, δ]; ring
      nlinarith only [hre_eq, hr0, hr1, hcos, hsmall, Real.cos_le_one θ_m]
    rw [abs_of_pos (by linarith : 0 < v₂.re)] at h1
    have hpi_le : Real.pi / n ≤ 4 / (n : ℝ) := div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have h4_le : 4 / (n : ℝ) ≤ 9 / 10 * δ := by
      have : 4 / (n : ℝ) = 4 / 100 * (100 / (n : ℝ)) := by ring
      linarith
    linarith
  let e₂ : ℂ := ((1 / ‖v₂‖ : ℝ) : ℂ) * v₂
  have hw₂ : |cross h₁ e₂| ≤ 3 * Real.pi * δ / n ∧ |cross h₂ e₂| ≤ 3 * Real.pi * δ / n := by
    have hbd_of : ∀ h : ℂ, m + (1 : ℝ) • h ∈ uCell n x → ‖h‖ ≤ 3 / (n : ℝ) →
        |cross h e₂| ≤ 3 * Real.pi * δ / n := by
      intro h hmh hh
      have hsc := single_vertex_cross_le (by omega) hx ⟨0, by omega⟩ hmh hm_cell
      have hu0 : uVert n (⟨0, by omega⟩ : Fin n) = 1 := by simp [uVert]
      rw [hu0, one_smul] at hsc
      have hcr_eq : cross (m + h - 1) (m - 1) = -cross h v₂ := by
        have h1 : m + h - 1 = (m - 1) + h := by ring
        have h2 : m - 1 = -v₂ := by simp [v₂]
        rw [h1, cross_add_left, cross_self, zero_add, h2]
        unfold cross; simp; ring
      rw [hcr_eq, abs_neg] at hsc
      have hm1_norm : ‖m - 1‖ = ‖v₂‖ := norm_sub_rev m 1
      have hmh1_norm : ‖m + h - 1‖ ≤ 3 * δ := by
        have htri : ‖m + h - 1‖ ≤ ‖m - 1‖ + ‖h‖ := by
          simpa [add_sub_right_comm] using norm_add_le (m - 1) h
        have h3_le : 3 / (n : ℝ) ≤ δ := by
          have : 3 / (n : ℝ) = 3 / 100 * (100 / (n : ℝ)) := by ring
          linarith
        rw [hm1_norm] at htri; linarith
      have hcr_smul : cross h e₂ = (1 / ‖v₂‖) * cross h v₂ := by
        change cross h ((1 / ‖v₂‖) • v₂) = _; exact cross_smul_right _ _ _
      rw [hcr_smul, abs_mul, abs_of_pos (div_pos one_pos hv2_pos), one_div,
        inv_mul_le_iff₀ hv2_pos]
      rw [hm1_norm] at hsc
      calc |cross h v₂| ≤ Real.pi / n * ‖m + h - 1‖ * ‖v₂‖ := hsc
        _ ≤ Real.pi / n * (3 * δ) * ‖v₂‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmh1_norm (by positivity)) hv2_pos.le
        _ = ‖v₂‖ * (3 * Real.pi * δ / n) := by ring
    exact ⟨hbd_of h₁ (hseg₁ 1 ⟨by norm_num, le_rfl⟩) hh₁,
      hbd_of h₂ (hseg₂ 1 ⟨by norm_num, le_rfl⟩) hh₂⟩
  have hdet : (1 / 40 : ℝ) ≤ |cross e₂ e₁| := by
    have he2_re : (1 / 2 : ℝ) ≤ e₂.re := by
      have : e₂.re = v₂.re / ‖v₂‖ := by simp [e₂]; ring
      rw [this, le_div_iff₀ hv2_pos]; linarith
    have he2_im : |e₂.im| ≤ 1 / 20 := by
      have : e₂.im = v₂.im / ‖v₂‖ := by simp [e₂]; ring
      rw [this, abs_div, abs_of_pos hv2_pos, div_le_iff₀ hv2_pos]
      have hpi4 : Real.pi / n ≤ 4 / (n : ℝ) := div_le_div_of_nonneg_right (by linarith) hn_pos.le
      have h4_le : 4 / (n : ℝ) ≤ 1 / 20 * δ := by
        have : 4 / (n : ℝ) = 4 / 100 * (100 / (n : ℝ)) := by ring
        linarith
      linarith
    have hv1_eq : v₁ = Complex.exp (Complex.I * (θ_m : ℂ)) * (Complex.exp (Complex.I * (α₁ : ℂ)) - (r : ℂ)) := by
      simp only [v₁]
      have h1 : Complex.exp (Complex.I * ((α₁ + θ_m : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (θ_m : ℂ)) * Complex.exp (Complex.I * (α₁ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hm, mul_sub, ← h1, mul_comm ((r : ℝ) : ℂ)]
    have hv1_norm_le : ‖v₁‖ ≤ 5 * Real.sqrt δ := by
      rw [hv1_eq, norm_mul, hθ_unit, one_mul]
      refine le_of_sq_le_sq_nn (norm_nonneg _) (by positivity) ?_
      rw [norm_exp_sub_r_sq r α₁, mul_pow, Real.sq_sqrt hδ_pos.le]
      have h2 := one_sub_cos_le_half_sq α₁
      have h3 : α₁ ^ 2 ≤ (45 / 10 * Real.sqrt δ) ^ 2 := sq_le_sq' (by linarith [hα₁.1]) hα₁.2
      rw [mul_pow, Real.sq_sqrt hδ_pos.le] at h3
      have h4 : 1 - 2 * r * Real.cos α₁ + r ^ 2 = δ ^ 2 + 2 * r * (1 - Real.cos α₁) := by simp only [δ]; ring
      rw [h4]; nlinarith only [hδ_pos, hδ_hi, hr0, hr1, h2, h3]
    have hv1_pos : 0 < ‖v₁‖ := by
      rw [hv1_eq, norm_mul, hθ_unit, one_mul]
      have := (norm_exp_sub_r_bounds hr0 α₁).1; linarith
    have he1_im : (4 / 25 : ℝ) ≤ e₁.im := by
      have hv1_im : v₁.im = Real.sin (α₁ + θ_m) - r * Real.sin θ_m := by
        simp only [v₁, Complex.sub_im, hm_im, exp_I_im]
      have hpin_sd : Real.pi / n ≤ 1 / 100 * Real.sqrt δ := by
        have h1 : Real.pi / n ≤ 4 / (n : ℝ) := div_le_div_of_nonneg_right (by linarith) hn_pos.le
        have h2 : 4 / (n : ℝ) ≤ 1 / 100 * (10 / Real.sqrt (n : ℝ)) := by
          rw [show (1 / 100 : ℝ) * (10 / Real.sqrt (n : ℝ)) = 1 / (10 * Real.sqrt (n : ℝ)) by ring,
            div_le_div_iff₀ hn_pos (by positivity)]
          have hsqn := Real.mul_self_sqrt hn_pos.le; nlinarith only [hsqn, hsqn_ge]
        linarith
      have hαθ_lo : 109 / 100 * Real.sqrt δ ≤ α₁ + θ_m := by linarith [hα₁.1, (abs_le.mp hθ_m).1]
      have hαθ_hi : α₁ + θ_m ≤ 1 / 2 := by
        have hsd_small : Real.sqrt δ ≤ 1 / 10 := by
          have h1 : δ ≤ 60 / 10 ^ 4 := by
            have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 60) (by norm_num) hsqn_ge
            linarith
          have := Real.sqrt_le_sqrt (h1.trans (by norm_num : (60 : ℝ) / 10 ^ 4 ≤ (1 / 10) ^ 2))
          rwa [Real.sqrt_sq (by norm_num)] at this
        linarith [hα₁.2, (abs_le.mp hθ_m).2]
      have hsin_ge := sin_ge_four_fifths (by linarith) hαθ_hi
      have hrm : |r * Real.sin θ_m| ≤ Real.pi / n := by
        rw [abs_mul, abs_of_pos hr0]
        calc r * |Real.sin θ_m| ≤ 1 * |θ_m| := mul_le_mul hr1.le Real.abs_sin_le_abs (abs_nonneg _) zero_le_one
          _ ≤ Real.pi / n := by linarith
      have hv1_im_ge : 8 / 10 * Real.sqrt δ ≤ v₁.im := by
        rw [hv1_im]; linarith [(abs_le.mp hrm).2]
      have he1_im_eq : e₁.im = v₁.im / ‖v₁‖ := by simp [e₁]; ring
      rw [he1_im_eq, le_div_iff₀ hv1_pos]; linarith
    have he1_re : |e₁.re| ≤ 1 := by
      have he1_norm : ‖e₁‖ = 1 := by
        simp only [e₁, norm_mul, Complex.norm_real, Real.norm_eq_abs, one_div,
          abs_inv, abs_of_pos hv1_pos, inv_mul_cancel₀ hv1_pos.ne']
      exact (Complex.abs_re_le_norm e₁).trans he1_norm.le
    have hcr_ge : 1 / 40 ≤ cross e₂ e₁ := by
      unfold cross
      have h1 : |e₂.im * e₁.re| ≤ 1 / 20 := by
        rw [abs_mul]; calc |e₂.im| * |e₁.re| ≤ (1 / 20) * 1 := mul_le_mul he2_im he1_re (abs_nonneg _) (by norm_num)
          _ = 1 / 20 := mul_one _
      have h2 := (abs_le.mp h1).2
      nlinarith only [he2_re, he1_im, h2]
    rw [abs_of_pos (by linarith)]; exact hcr_ge
  refine (area_le_of_two_dirs (by norm_num : (0 : ℝ) < 1 / 40) hdet hw₂ hw₁).trans ?_
  have hprod : Real.sqrt ((2 * Real.pi / n) * (75 / Real.sqrt δ)) * (5 * Real.sqrt δ) * δ ≤
      4000 * Real.sqrt Real.pi / n := by
    have h1 : Real.sqrt ((2 * Real.pi / n) * (75 / Real.sqrt δ)) * Real.sqrt δ * δ =
        Real.sqrt (150 * Real.pi / n) * (δ * Real.sqrt (Real.sqrt δ)) := by
      have hsqd := Real.mul_self_sqrt hδ_pos.le
      rw [← Real.sqrt_mul (by positivity)]
      have hmul : (2 * Real.pi / n) * (75 / Real.sqrt δ) * δ = (150 * Real.pi / n) * Real.sqrt δ := by
        field_simp [hsd_pos.ne']; linarith [hsqd]
      rw [hmul, Real.sqrt_mul (by positivity)]; ring
    have hsd_le1 : Real.sqrt (Real.sqrt δ) ≤ 1 := by
      have : Real.sqrt δ ≤ 1 := by linarith
      calc Real.sqrt (Real.sqrt δ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt this
        _ = 1 := Real.sqrt_one
    have hδ_sd : δ * Real.sqrt (Real.sqrt δ) ≤ 60 / Real.sqrt (n : ℝ) := by
      have hR4' : δ < 60 / Real.sqrt (n : ℝ) := hR4
      nlinarith only [hδ_pos, hsd_le1, hR4']
    have h2 : Real.sqrt (150 * Real.pi / n) * (60 / Real.sqrt (n : ℝ)) ≤ 800 * Real.sqrt Real.pi / n := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
      have hsq150 : Real.sqrt 150 ≤ 13 :=
        le_of_sq_le_sq_nn (Real.sqrt_nonneg 150) (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
      have hmul : Real.sqrt 150 * Real.sqrt Real.pi / Real.sqrt (n : ℝ) * (60 / Real.sqrt (n : ℝ)) =
          (60 * Real.sqrt 150) * Real.sqrt Real.pi / (n : ℝ) := by
        have hsqn := Real.mul_self_sqrt hn_pos.le
        field_simp [(Real.sqrt_pos.mpr hn_pos).ne']; linarith [hsqn]
      rw [hmul]; apply div_le_div_of_nonneg_right _ hn_pos.le
      nlinarith only [hsq150, Real.sqrt_nonneg Real.pi]
    have hl : Real.sqrt ((2 * Real.pi / n) * (75 / Real.sqrt δ)) * (5 * Real.sqrt δ) * δ =
        5 * (Real.sqrt ((2 * Real.pi / n) * (75 / Real.sqrt δ)) * Real.sqrt δ * δ) := by ring
    rw [hl, h1]
    have hstep : Real.sqrt (150 * Real.pi / n) * (δ * Real.sqrt (Real.sqrt δ)) ≤
        Real.sqrt (150 * Real.pi / n) * (60 / Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hδ_sd (by positivity)
    have h4000 : 5 * (800 * Real.sqrt Real.pi / (n : ℝ)) = 4000 * Real.sqrt Real.pi / (n : ℝ) := by ring
    linarith
  have heq : 4608 * (3 * Real.pi * δ / n) *
      ((9 * Real.pi / (2 * n)) * Real.sqrt ((2 * Real.pi / n) * (75 / Real.sqrt δ)) * (5 * Real.sqrt δ)) / (1 / 40) =
      (4608 * 40 * 27 * Real.pi ^ 2 / (2 * (n : ℝ) ^ 2)) *
        (Real.sqrt ((2 * Real.pi / n) * (75 / Real.sqrt δ)) * (5 * Real.sqrt δ) * δ) := by ring
  rw [heq]
  calc _ ≤ (4608 * 40 * 27 * Real.pi ^ 2 / (2 * (n : ℝ) ^ 2)) * (4000 * Real.sqrt Real.pi / n) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (4608 * 40 * 27 * 2000 * Real.pi ^ 2 * Real.sqrt Real.pi) / (n : ℝ) ^ 3 := by ring
    _ ≤ 10 ^ 14 / (n : ℝ) ^ 3 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hsqpi : Real.sqrt Real.pi ≤ 2 :=
          le_of_sq_le_sq_nn (Real.sqrt_nonneg Real.pi) (by norm_num) (by rw [Real.sq_sqrt Real.pi_pos.le]; linarith)
        have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith only [hpi_hi, Real.pi_pos]
        nlinarith only [hpi2, hsqpi, Real.pi_pos, Real.sqrt_nonneg Real.pi]

/-- Analytic helper for `uCell n x` in the interior/boundary regimes (`20000 / n < ‖m‖ < 1 - 100 / n`). -/
lemma analytic_regimes_area_le {n : ℕ} (hn : 10 ^ 8 ≤ n) {x : ℂ} (hx : x ∈ uCut n)
    {r θ_m : ℝ} (hr_lo : 20000 / (n : ℝ) < r) (hr_hi : r < 1 - 100 / (n : ℝ))
    (hθ_m : |θ_m| ≤ Real.pi / n)
    {m h₁ h₂ : ℂ} (hm : m = ((r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)))
    (hm_cell : m ∈ uCell n x)
    (hseg₁ : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₁ ∈ uCell n x)
    (hseg₂ : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₂ ∈ uCell n x)
    (hh₁ : ‖h₁‖ ≤ 3 / (n : ℝ)) (hh₂ : ‖h₂‖ ≤ 3 / (n : ℝ)) :
    2304 * |cross h₁ h₂| ≤ 10 ^ 14 / (n : ℝ) ^ 3 := by
  have hcell_sub := uCell_subset_uCut (by omega) hx
  have hseg₁' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₁ ∈ uCut n := fun t ht => hcell_sub (hseg₁ t ht)
  have hseg₂' : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h₂ ∈ uCut n := fun t ht => hcell_sub (hseg₂ t ht)
  by_cases hR2a : r ≤ 1 / 5
  · exact regime_R2a_le hn hr_lo hR2a hθ_m hm hseg₁' hseg₂' hh₁ hh₂
  · push_neg at hR2a
    by_cases hR2b1 : r ≤ 1 / 3
    · exact regime_R2b1_le hn hR2a hR2b1 hθ_m hm hseg₁' hseg₂' hh₁ hh₂
    · push_neg at hR2b1
      by_cases hR2b2 : r ≤ 1 / 2
      · exact regime_R2b2_le hn hR2b1 hR2b2 hθ_m hm hseg₁' hseg₂' hh₁ hh₂
      · push_neg at hR2b2
        by_cases hR2b3 : r ≤ 3 / 4
        · exact regime_R2b3_le hn hR2b2 hR2b3 hθ_m hm hseg₁' hseg₂' hh₁ hh₂
        · push_neg at hR2b3
          by_cases hR3 : 60 / Real.sqrt (n : ℝ) ≤ 1 - r
          · exact regime_R3_le hn hR2b3 hr_hi hR3 hθ_m hm hseg₁' hseg₂' hh₁ hh₂
          · push_neg at hR3
            exact regime_R4_le hn hx hR2b3 hr_hi hR3 hθ_m hm hm_cell hseg₁ hseg₂ hh₁ hh₂

/-- **Universal Upper Bound on Unit-Circle Non-Centre Cells** for `n ≥ 10^8`:
Every non-centre cell `uCell n x` has `volume (uCell n x) ≤ 10^14 / n^3`. -/
lemma uCell_area_upper_bound {n : ℕ} (hn : 10 ^ 8 ≤ n) {x : ℂ} (hx : x ∈ uCut n)
    (h0 : (0 : ℂ) ∉ uCell n x) :
    volume (uCell n x) ≤ ENNReal.ofReal (10 ^ 14 / (n : ℝ) ^ 3) := by
  have hx_mem : x ∈ uCell n x := ⟨hx.1, fun _ _ _ => ⟨id, id⟩⟩
  have hdiam := cell_diam_le (by omega) hx
  -- Pick max-area triangle vectors m, h₁, h₂ in uCell n x!
  rcases exists_max_triangle_vectors (uCell_isOpen n x) (uCell_convex n x) ⟨x, hx_mem⟩
    (fun z hz w hw => hdiam z w hz hw)
    with ⟨m, h₁, h₂, hm_cell, hseg₁, hseg₂, hh₁, hh₂, hvol_le⟩
  have hm_cut : m ∈ uCut n := uCell_subset_uCut (by omega) hx hm_cell
  have hcell_eq : uCell n m = uCell n x := by
    rw [← connectedComponentIn_uCut_eq_uCell (by omega) hm_cut,
      ← connectedComponentIn_uCut_eq_uCell (by omega) hx]
    have hm_cc : m ∈ connectedComponentIn (uCut n) x := by
      rwa [connectedComponentIn_uCut_eq_uCell (by omega) hx]
    exact (connectedComponentIn_eq hm_cc).symm
  have h0_m : (0 : ℂ) ∉ uCell n m := hcell_eq.symm ▸ h0
  rw [← hcell_eq] at hm_cell hseg₁ hseg₂ hvol_le ⊢
  -- Case 1: ‖m‖ ≤ 20000 / n (Regime 1)
  by_cases hR1 : ‖m‖ ≤ 20000 / (n : ℝ)
  · exact (regime1_area_le hn hm_cut h0_m hR1).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  · push_neg at hR1
    have hm_ne0 : m ≠ 0 := by
      intro h0'; rw [h0', norm_zero] at hR1; linarith [show (0 : ℝ) < 20000 / n by positivity]
    -- Rotate by uVert n k so m' = uVert n k * m has |θ_m| ≤ π / n!
    rcases exists_rotate_small_angle (n := n) (by omega) m hm_ne0 with ⟨k, θ_m, hθ_m, hrot_m⟩
    rcases rotate_uCell_eq (by omega) k hm_cut with ⟨hm'_cut, h0_m', hvol_eq, himg⟩
    rw [← hvol_eq]
    let m' := uVert n k * m
    have hm'_norm : ‖m'‖ = ‖m‖ := by simp only [m', norm_mul, uVert_norm, one_mul]
    have hm'_pol : m' = ((‖m'‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_m : ℂ)) := by
      rw [hm'_norm]; exact hrot_m
    -- Case 2: 1 - ‖m'‖ ≤ 10 / n² (Regime 5b)
    by_cases hR5b : 1 - ‖m'‖ ≤ 10 / (n : ℝ) ^ 2
    · exact (regime5b_area_le hn hm'_cut hθ_m hm'_pol hR5b).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    · push_neg at hR5b
      -- Case 3: 10 / n² < 1 - ‖m'‖ ≤ 100 / n (Regime 5a)
      by_cases hR5a : 1 - ‖m'‖ ≤ 100 / (n : ℝ)
      · exact (regime5a_area_le hn hm'_cut hθ_m hm'_pol hR5b hR5a).trans
          (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
      · -- Case 4: 20000 / n < ‖m'‖ < 1 - 100 / n (Analytic Regimes R2a, R2b1, R2b2, R2b3, R3, R4)
        push_neg at hR5a
        let h₁' := uVert n k * h₁
        let h₂' := uVert n k * h₂
        have h32_le : (32 / (n : ℝ)) / 12 ≤ 3 / (n : ℝ) := by
          rw [show (32 / (n : ℝ)) / 12 = (8 / 3) / (n : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        have hh₁' : ‖h₁'‖ ≤ 3 / (n : ℝ) := by
          simp only [h₁', norm_mul, uVert_norm, one_mul]; linarith
        have hh₂' : ‖h₂'‖ ≤ 3 / (n : ℝ) := by
          simp only [h₂', norm_mul, uVert_norm, one_mul]; linarith
        have hseg₁' : ∀ t ∈ Icc (-1 : ℝ) 1, m' + t • h₁' ∈ uCell n m' := by
          intro t ht
          rw [← himg]
          refine ⟨m + t • h₁, hseg₁ t ht, ?_⟩
          simp only [m', h₁', Complex.real_smul]; ring
        have hseg₂' : ∀ t ∈ Icc (-1 : ℝ) 1, m' + t • h₂' ∈ uCell n m' := by
          intro t ht
          rw [← himg]
          refine ⟨m + t • h₂, hseg₂ t ht, ?_⟩
          simp only [m', h₂', Complex.real_smul]; ring
        have hm'_cell : m' ∈ uCell n m' := ⟨hm'_cut.1, fun _ _ _ => ⟨id, id⟩⟩
        have hcr_eq : |cross h₁' h₂'| = |cross h₁ h₂| := by
          simp only [h₁', h₂', cross_mul_unit (uVert n k) h₁ h₂ (uVert_norm n k)]
        have hvol_le' : volume (uCell n m') ≤ ENNReal.ofReal (2304 * |cross h₁' h₂'|) := by
          rw [hvol_eq, hcr_eq]; exact hvol_le
        refine hvol_le'.trans (ENNReal.ofReal_le_ofReal ?_)
        exact analytic_regimes_area_le hn hm'_cut (by linarith) (by linarith) hθ_m hm'_pol
          hm'_cell hseg₁' hseg₂' hh₁' hh₂'

end OMA.P_mo_436753

open OMA.S_mo_436753 OMA.P_mo_436753 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_436753.main := by
  -- Choose c = 1/8 and C = max (10^14) (4 * (10^8)^3) = 4 * 10^24!
  refine ⟨1 / 8, 4 * (10 : ℝ) ^ 24, by norm_num, by positivity, fun n hn => ?_⟩
  -- Existence of maximum of nonCentreCellAreas n via finiteness & nonemptiness of uNonCentreCellAreas n!
  have hfin_u : (uNonCentreCellAreas n).Finite := uNonCentreCellAreas_finite (by omega)
  rcases lower_bound_uCut hn with ⟨A₀, hA₀_mem, hA₀_ge⟩
  have hne_u : (uNonCentreCellAreas n).Nonempty := ⟨A₀, hA₀_mem⟩
  have hfin : (nonCentreCellAreas n).Finite := by
    rw [nonCentreCellAreas_eq_rescale hn]; exact hfin_u.image _
  have hne : (nonCentreCellAreas n).Nonempty := by
    rw [nonCentreCellAreas_eq_rescale hn]; exact hne_u.image _
  let F : Finset ℝ := hfin.toFinset
  have hF_ne : F.Nonempty := by rwa [Set.Finite.toFinset_nonempty]
  let A : ℝ := F.max' hF_ne
  have hA_greatest : IsGreatest (nonCentreCellAreas n) A := by
    constructor
    · exact hfin.mem_toFinset.mp (Finset.max'_mem F hF_ne)
    · intro B hB
      exact Finset.le_max' F B (hfin.mem_toFinset.mpr hB)
  refine ⟨A, hA_greatest, ?_, ?_⟩
  · -- Lower bound: 1/8 ≤ n * A
    have hA_ge : (R n) ^ 2 * A₀ ≤ A := by
      apply hA_greatest.2
      rw [nonCentreCellAreas_eq_rescale hn]
      exact mem_image_of_mem _ hA₀_mem
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (1 / 8 : ℝ) ≤ (n : ℝ) * ((R n) ^ 2 * A₀) := hA₀_ge
      _ ≤ (n : ℝ) * A := mul_le_mul_of_nonneg_left hA_ge hn_nn
  · -- Upper bound: n * A ≤ 4 * 10^24
    have hA_in : A ∈ (fun B => (R n) ^ 2 * B) '' uNonCentreCellAreas n := by
      rw [← nonCentreCellAreas_eq_rescale hn]; exact hA_greatest.1
    rcases hA_in with ⟨B, ⟨x, hx, h0, rfl⟩, hA_eq⟩
    dsimp only at hA_eq
    rw [← hA_eq]
    rw [connectedComponentIn_uCut_eq_uCell (by omega) hx] at h0 ⊢
    have hR_le : R n ≤ (n : ℝ) := R_le_n hn
    have hR_pos : 0 < R n := R_pos hn
    by_cases hbig : 10 ^ 8 ≤ n
    · have hvol := uCell_area_upper_bound hbig hx h0
      have hB_le : (volume (uCell n x)).toReal ≤ 10 ^ 14 / (n : ℝ) ^ 3 := by
        have hfin_v : volume (uCell n x) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have hn_pos : (0 : ℝ) < n := by positivity
      calc (n : ℝ) * ((R n) ^ 2 * (volume (uCell n x)).toReal)
          ≤ (n : ℝ) * ((n : ℝ) ^ 2 * (10 ^ 14 / (n : ℝ) ^ 3)) := by
            have h1 : (R n) ^ 2 ≤ (n : ℝ) ^ 2 := sq_le_sq' (by linarith) hR_le
            have h2 : 0 ≤ (volume (uCell n x)).toReal := ENNReal.toReal_nonneg
            have h3 : (R n) ^ 2 * (volume (uCell n x)).toReal ≤ (n : ℝ) ^ 2 * (10 ^ 14 / (n : ℝ) ^ 3) :=
              mul_le_mul h1 hB_le h2 (by positivity)
            exact mul_le_mul_of_nonneg_left h3 hn_pos.le
        _ = 10 ^ 14 := by field_simp [hn_pos.ne']
        _ ≤ 4 * (10 : ℝ) ^ 24 := by norm_num
    · -- Small n < 10^8: uCell n x ⊆ [-1, 1] × [-1, 1], so volume ≤ 4!
      have hsub_box : uCell n x ⊆ (fun p : ℝ × ℝ => (0 : ℂ) + p.1 • (1 : ℂ) + p.2 • Complex.I) ''
          (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
        intro z hz
        have hlt := uCut_norm_lt_one (uCell_subset_uCut (by omega) hx hz)
        refine ⟨(z.re, z.im), ⟨abs_le.mp ((Complex.abs_re_le_norm z).trans hlt.le),
          abs_le.mp ((Complex.abs_im_le_norm z).trans hlt.le)⟩, ?_⟩
        apply Complex.ext <;> simp [Complex.real_smul]
      have hvol_le4 : volume (uCell n x) ≤ ENNReal.ofReal 4 := by
        have h1 := (measure_mono hsub_box).trans (volume_affine_box_le 0 1 Complex.I zero_le_one zero_le_one)
        have hcr : |cross (1 : ℂ) Complex.I| = 1 := by unfold cross; simp
        rw [hcr] at h1; simpa using h1
      have hB_le : (volume (uCell n x)).toReal ≤ 4 := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le4
        rwa [ENNReal.toReal_ofReal (by norm_num)] at this
      have hn_lt : (n : ℝ) ≤ 10 ^ 8 := by exact_mod_cast (show n ≤ 10 ^ 8 by omega)
      have hR_le' : R n ≤ 10 ^ 8 := hR_le.trans hn_lt
      calc (n : ℝ) * ((R n) ^ 2 * (volume (uCell n x)).toReal)
          ≤ (10 ^ 8 : ℝ) * ((10 ^ 8 : ℝ) ^ 2 * 4) := by
            have h1 : (R n) ^ 2 ≤ (10 ^ 8 : ℝ) ^ 2 := sq_le_sq' (by linarith) hR_le'
            have h2 : (R n) ^ 2 * (volume (uCell n x)).toReal ≤ (10 ^ 8 : ℝ) ^ 2 * 4 :=
              mul_le_mul h1 hB_le ENNReal.toReal_nonneg (by positivity)
            exact mul_le_mul hn_lt h2 (by positivity) (by positivity)
        _ = 4 * (10 : ℝ) ^ 24 := by ring

