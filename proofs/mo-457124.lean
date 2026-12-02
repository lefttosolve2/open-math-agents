import OMAStatements.S_mo_457124

namespace MO457124Aux

open MeasureTheory Set Filter Topology
open OMA.S_mo_457124 (Space unitBall PreservesImageVolume)

-- Module 1: Smooth area-preserving sinusoidal shears on Space 2

private noncomputable def shearV (A ω : ℝ) (p : Space 2) : Space 2 :=
  ![p 0, p 1 + A * Real.sin (ω * p 0)]

private def swap2 (p : Space 2) : Space 2 :=
  ![p 1, p 0]

private noncomputable def shearH (A ω : ℝ) (p : Space 2) : Space 2 :=
  ![p 0 + A * Real.sin (ω * p 1), p 1]

private lemma shearH_eq_comp (A ω : ℝ) :
    shearH A ω = swap2 ∘ shearV A ω ∘ swap2 := by
  ext p i
  fin_cases i <;> simp [shearH, shearV, swap2]

private lemma shearV_left_inv (A ω : ℝ) :
    Function.LeftInverse (shearV (-A) ω) (shearV A ω) := by
  intro p
  ext i
  fin_cases i <;> simp [shearV]

private lemma swap2_involutive : Function.Involutive swap2 := by
  intro p
  ext i
  fin_cases i <;> simp [swap2]

private lemma shearH_left_inv (A ω : ℝ) :
    Function.LeftInverse (shearH (-A) ω) (shearH A ω) := by
  intro p
  ext i
  fin_cases i <;> simp [shearH]

private lemma shearV_differentiable (A ω : ℝ) : Differentiable ℝ (shearV A ω) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · simpa [shearV] using (differentiable_apply (0 : Fin 2) : Differentiable ℝ fun p : Space 2 => p 0)
  · change Differentiable ℝ (fun p : Space 2 => p 1 + A * Real.sin (ω * p 0))
    fun_prop

private lemma swap2_differentiable : Differentiable ℝ swap2 := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · simpa [swap2] using (differentiable_apply (1 : Fin 2) : Differentiable ℝ fun p : Space 2 => p 1)
  · simpa [swap2] using (differentiable_apply (0 : Fin 2) : Differentiable ℝ fun p : Space 2 => p 0)

private lemma shearH_differentiable (A ω : ℝ) : Differentiable ℝ (shearH A ω) := by
  rw [shearH_eq_comp]
  exact swap2_differentiable.comp ((shearV_differentiable A ω).comp swap2_differentiable)

private noncomputable def shearProd (A ω : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1, q.2 + A * Real.sin (ω * q.1))

private lemma shearProd_continuous (A ω : ℝ) : Continuous (shearProd A ω) := by
  unfold shearProd
  fun_prop

private lemma shearProd_measurePreserving (A ω : ℝ) :
    MeasurePreserving (shearProd A ω) (volume : Measure (ℝ × ℝ)) volume := by
  have hmeas : Measurable (shearProd A ω) := (shearProd_continuous A ω).measurable
  refine ⟨hmeas, ?_⟩
  ext E hE
  rw [Measure.map_apply hmeas hE]
  change (volume.prod volume) (shearProd A ω ⁻¹' E) = (volume.prod volume) E
  rw [Measure.prod_apply (hmeas hE), Measure.prod_apply hE]
  refine lintegral_congr fun x => ?_
  have hpre : Prod.mk x ⁻¹' (shearProd A ω ⁻¹' E) =
      (fun y : ℝ => y + A * Real.sin (ω * x)) ⁻¹' (Prod.mk x ⁻¹' E) := by
    ext y
    simp [shearProd]
  rw [hpre]
  exact MeasureTheory.measure_preimage_add_right (μ := (volume : Measure ℝ)) _ _

private lemma shearV_eq_finTwoArrow (A ω : ℝ) :
    shearV A ω =
      (MeasurableEquiv.finTwoArrow (α := ℝ)).symm ∘
        shearProd A ω ∘ MeasurableEquiv.finTwoArrow := by
  ext p i
  fin_cases i <;> simp [shearV, shearProd, MeasurableEquiv.finTwoArrow]

private lemma swap2_eq_finTwoArrow :
    swap2 =
      (MeasurableEquiv.finTwoArrow (α := ℝ)).symm ∘
        Prod.swap ∘ MeasurableEquiv.finTwoArrow := by
  ext p i
  fin_cases i <;> simp [swap2, MeasurableEquiv.finTwoArrow]

private lemma shearV_measurePreserving (A ω : ℝ) :
    MeasurePreserving (shearV A ω) (volume : Measure (Space 2)) volume := by
  rw [shearV_eq_finTwoArrow]
  have he := MeasureTheory.volume_preserving_finTwoArrow ℝ
  exact (he.symm.comp (shearProd_measurePreserving A ω)).comp he

private lemma swap2_measurePreserving :
    MeasurePreserving swap2 (volume : Measure (Space 2)) volume := by
  rw [swap2_eq_finTwoArrow]
  have he := MeasureTheory.volume_preserving_finTwoArrow ℝ
  exact (he.symm.comp Measure.measurePreserving_swap).comp he

private lemma shearH_measurePreserving (A ω : ℝ) :
    MeasurePreserving (shearH A ω) (volume : Measure (Space 2)) volume := by
  rw [shearH_eq_comp]
  exact (swap2_measurePreserving.comp (shearV_measurePreserving A ω)).comp swap2_measurePreserving

private lemma preservesImageVolume_of_inv_mp {g ginv : Space 2 → Space 2}
    (hL : Function.LeftInverse ginv g) (hR : Function.RightInverse ginv g)
    (hmp : MeasurePreserving ginv (volume : Measure (Space 2)) volume) :
    PreservesImageVolume g := by
  intro A _ hA
  have himg : g '' A = ginv ⁻¹' A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [hL x] using hx
    · intro hy
      exact ⟨ginv y, hy, hR y⟩
  rw [himg]
  obtain ⟨t, ht, hAt⟩ := hA
  have hpre_ae : ginv ⁻¹' A =ᵐ[volume] ginv ⁻¹' t :=
    hmp.quasiMeasurePreserving.preimage_ae_eq hAt
  refine ⟨⟨ginv ⁻¹' t, hmp.measurable ht, hpre_ae⟩, ?_⟩
  calc
    volume (ginv ⁻¹' A) = volume (ginv ⁻¹' t) := measure_congr hpre_ae
    _ = (Measure.map ginv volume) t := (Measure.map_apply hmp.measurable ht).symm
    _ = volume t := by rw [hmp.map_eq]
    _ = volume A := (measure_congr hAt).symm

-- Module 2: Sinusoidal extrema and 1D subinterval crossing lemma

private lemma exists_sin_neg_one_and_pos_one {ω a b : ℝ} (hω : 0 < ω)
    (hab : 4 * Real.pi / ω ≤ b - a) :
    ∃ x₁ ∈ Icc a b, ∃ x₂ ∈ Icc a b, Real.sin (ω * x₁) = -1 ∧ Real.sin (ω * x₂) = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  let m : ℤ := ⌈(ω * a + Real.pi / 2) / (2 * Real.pi)⌉
  have hm_ge : (ω * a + Real.pi / 2) / (2 * Real.pi) ≤ (m : ℝ) := Int.le_ceil _
  have hm_lt : (m : ℝ) < (ω * a + Real.pi / 2) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
  have hm_ge' : ω * a + Real.pi / 2 ≤ (m : ℝ) * (2 * Real.pi) := (div_le_iff₀ h2pi).mp hm_ge
  have hm_lt' : (m : ℝ) * (2 * Real.pi) < ω * a + Real.pi / 2 + 2 * Real.pi := by
    have := (mul_lt_mul_of_pos_right hm_lt h2pi)
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt h2pi)] at this
    linarith
  have hba' : 4 * Real.pi ≤ ω * (b - a) := by
    have := (div_le_iff₀ hω).mp hab
    linarith
  let x₁ : ℝ := (2 * (m : ℝ) - 1 / 2) * Real.pi / ω
  let x₂ : ℝ := (2 * (m : ℝ) + 1 / 2) * Real.pi / ω
  have hx1_ge : a ≤ x₁ := by
    dsimp [x₁]
    rw [le_div_iff₀ hω]
    linarith
  have hx1_le_x2 : x₁ ≤ x₂ := by
    dsimp [x₁, x₂]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hω)
  have hx2_le : x₂ ≤ b := by
    dsimp [x₂]
    rw [div_le_iff₀ hω]
    linarith
  have hsin1 : Real.sin (ω * x₁) = -1 := by
    have harg : ω * x₁ = -Real.pi / 2 + (m : ℝ) * (2 * Real.pi) := by
      dsimp [x₁]
      field_simp [ne_of_gt hω]
      ring
    rw [harg, Real.sin_add_int_mul_two_pi, neg_div, Real.sin_neg, Real.sin_pi_div_two]
  have hsin2 : Real.sin (ω * x₂) = 1 := by
    have harg : ω * x₂ = Real.pi / 2 + (m : ℝ) * (2 * Real.pi) := by
      dsimp [x₂]
      field_simp [ne_of_gt hω]
      ring
    rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
  exact ⟨x₁, ⟨hx1_ge, hx1_le_x2.trans hx2_le⟩, x₂, ⟨hx1_ge.trans hx1_le_x2, hx2_le⟩, hsin1, hsin2⟩

private lemma exists_subinterval_crossing {φ : ℝ → ℝ} {u v L R : ℝ}
    (hcont : Continuous φ) (huv : u ≤ v) (hLR : L < R)
    (hu : φ u ≤ L) (hv : R ≤ φ v) :
    ∃ a b : ℝ, u ≤ a ∧ a ≤ b ∧ b ≤ v ∧
      (∀ t ∈ Icc a b, L ≤ φ t ∧ φ t ≤ R) ∧ φ a = L ∧ φ b = R := by
  let S_R : Set ℝ := Icc u v ∩ {t | R ≤ φ t}
  have hSR_ne : S_R.Nonempty := ⟨v, ⟨huv, le_rfl⟩, hv⟩
  have hSR_bdd : BddBelow S_R := ⟨u, fun t ht => ht.1.1⟩
  have hSR_closed : IsClosed S_R := isClosed_Icc.inter (isClosed_le continuous_const hcont)
  let b : ℝ := sInf S_R
  have hb_mem : b ∈ S_R := hSR_closed.csInf_mem hSR_ne hSR_bdd
  have hbu : u ≤ b := hb_mem.1.1
  have hbv : b ≤ v := hb_mem.1.2
  have hφb_ge : R ≤ φ b := hb_mem.2
  have hφb_eq : φ b = R := by
    by_contra hne
    have hgt : R < φ b := lt_of_le_of_ne hφb_ge (Ne.symm hne)
    have hub : u < b := by
      rcases eq_or_lt_of_le hbu with heq | hlt
      · rw [← heq] at hgt; linarith
      · exact hlt
    have hopen : IsOpen {t | R < φ t} := isOpen_lt continuous_const hcont
    obtain ⟨ε, hεpos, hε⟩ := Metric.isOpen_iff.mp hopen b hgt
    let t0 : ℝ := max u (b - ε / 2)
    have ht0_lt : t0 < b := max_lt hub (by linarith)
    have ht0_Icc : t0 ∈ Icc u v := ⟨le_max_left _ _, le_trans (le_of_lt ht0_lt) hbv⟩
    have ht0_ball : t0 ∈ Metric.ball b ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      have : b - ε / 2 ≤ t0 := le_max_right _ _
      linarith
    have ht0_mem : t0 ∈ S_R := ⟨ht0_Icc, show R ≤ φ t0 from le_of_lt (hε ht0_ball)⟩
    have hb_le : b ≤ t0 := csInf_le hSR_bdd ht0_mem
    linarith
  have hleR : ∀ t ∈ Icc u b, φ t ≤ R := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact le_of_eq hφb_eq
    · by_contra hnot
      have hgt : R < φ t := lt_of_not_ge hnot
      have ht_mem : t ∈ S_R := ⟨⟨ht.1, le_trans ht.2 hbv⟩, le_of_lt hgt⟩
      have hb_le : b ≤ t := csInf_le hSR_bdd ht_mem
      linarith
  let S_L : Set ℝ := Icc u b ∩ {t | φ t ≤ L}
  have hSL_ne : S_L.Nonempty := ⟨u, ⟨le_rfl, hbu⟩, hu⟩
  have hSL_bdd : BddAbove S_L := ⟨b, fun t ht => ht.1.2⟩
  have hSL_closed : IsClosed S_L := isClosed_Icc.inter (isClosed_le hcont continuous_const)
  let a : ℝ := sSup S_L
  have ha_mem : a ∈ S_L := hSL_closed.csSup_mem hSL_ne hSL_bdd
  have hau : u ≤ a := ha_mem.1.1
  have hab : a ≤ b := ha_mem.1.2
  have hφa_le : φ a ≤ L := ha_mem.2
  have hφa_eq : φ a = L := by
    by_contra hne
    have hlt : φ a < L := lt_of_le_of_ne hφa_le hne
    have hab_lt : a < b := by
      rcases eq_or_lt_of_le hab with heq | h
      · rw [heq] at hlt; linarith
      · exact h
    have hopen : IsOpen {t | φ t < L} := isOpen_lt hcont continuous_const
    obtain ⟨ε, hεpos, hε⟩ := Metric.isOpen_iff.mp hopen a hlt
    let t0 : ℝ := min b (a + ε / 2)
    have ht0_gt : a < t0 := lt_min hab_lt (by linarith)
    have ht0_Icc : t0 ∈ Icc u b := ⟨le_trans hau (le_of_lt ht0_gt), min_le_left _ _⟩
    have ht0_ball : t0 ∈ Metric.ball a ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      have : t0 ≤ a + ε / 2 := min_le_right _ _
      linarith
    have ht0_mem : t0 ∈ S_L := ⟨ht0_Icc, show φ t0 ≤ L from le_of_lt (hε ht0_ball)⟩
    have hle_a : t0 ≤ a := le_csSup hSL_bdd ht0_mem
    linarith
  have hgeL : ∀ t ∈ Icc a b, L ≤ φ t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · exact le_of_eq hφa_eq.symm
    · by_contra hnot
      have hlt : φ t < L := lt_of_not_ge hnot
      have ht_mem : t ∈ S_L := ⟨⟨le_trans hau ht.1, ht.2⟩, le_of_lt hlt⟩
      have hle_a : t ≤ a := le_csSup hSL_bdd ht_mem
      linarith
  exact ⟨a, b, hau, hab, hbv, fun t ht => ⟨hgeL t ht, hleR t ⟨le_trans hau ht.1, ht.2⟩⟩, hφa_eq, hφb_eq⟩

private lemma exists_subinterval_crossing_symm {φ : ℝ → ℝ} {t₁ t₂ L R : ℝ}
    (hcont : Continuous φ) (hLR : L < R)
    (h1 : φ t₁ ≤ L) (h2 : R ≤ φ t₂) :
    ∃ a b : ℝ, min t₁ t₂ ≤ a ∧ a ≤ b ∧ b ≤ max t₁ t₂ ∧
      (∀ t ∈ Icc a b, L ≤ φ t ∧ φ t ≤ R) ∧ |φ b - φ a| = R - L := by
  by_cases hle : t₁ ≤ t₂
  · obtain ⟨a, b, ha, hab, hb, hband, hφa, hφb⟩ :=
      exists_subinterval_crossing hcont hle hLR h1 h2
    refine ⟨a, b, by simpa [min_eq_left hle] using ha, hab,
      by simpa [max_eq_right hle] using hb, hband, ?_⟩
    rw [hφa, hφb, abs_of_pos (by linarith)]
  · have hle2 : t₂ ≤ t₁ := le_of_not_ge hle
    have hcont_neg : Continuous (fun t => -φ t) := hcont.neg
    obtain ⟨a, b, ha, hab, hb, hband, hφa, hφb⟩ :=
      exists_subinterval_crossing hcont_neg hle2 (by linarith : -R < -L)
        (by linarith : -φ t₂ ≤ -R) (by linarith : -L ≤ -φ t₁)
    refine ⟨a, b, by simpa [min_eq_right hle2] using ha, hab,
      by simpa [max_eq_left hle2] using hb,
      fun t ht => ⟨by linarith [(hband t ht).2], by linarith [(hband t ht).1]⟩, ?_⟩
    have hfa : φ a = R := by linarith
    have hfb : φ b = L := by linarith
    rw [hfa, hfb, abs_of_neg (by linarith)]
    ring

-- Module 3: Explicit double-shear iteration, uniform convergence, and density invariant

private noncomputable def δ (k : ℕ) : ℝ := (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k

private lemma δ_pos (k : ℕ) : 0 < δ k := by
  unfold δ
  positivity

private lemma δ_succ (k : ℕ) : δ (k + 1) = δ k / 2 := by
  unfold δ
  rw [pow_succ]
  ring

private noncomputable def stepMap (k : ℕ) : Space 2 → Space 2 :=
  shearH (2 * δ k) (4 * Real.pi / δ k) ∘ shearV (2 * δ k) (4 * Real.pi / δ k)

private noncomputable def stepInv (k : ℕ) : Space 2 → Space 2 :=
  shearV (-(2 * δ k)) (4 * Real.pi / δ k) ∘ shearH (-(2 * δ k)) (4 * Real.pi / δ k)

private noncomputable def uSeq : ℕ → Space 2 → Space 2
  | 0 => id
  | k + 1 => stepMap k ∘ uSeq k

private noncomputable def uInv : ℕ → Space 2 → Space 2
  | 0 => id
  | k + 1 => uInv k ∘ stepInv k

private lemma step_left_inv (k : ℕ) : Function.LeftInverse (stepInv k) (stepMap k) := by
  intro p
  dsimp [stepInv, stepMap]
  rw [shearH_left_inv, shearV_left_inv]

private lemma step_right_inv (k : ℕ) : Function.RightInverse (stepInv k) (stepMap k) := by
  intro p
  dsimp [stepInv, stepMap]
  have h1 := shearV_left_inv (-(2 * δ k)) (4 * Real.pi / δ k)
  have h2 := shearH_left_inv (-(2 * δ k)) (4 * Real.pi / δ k)
  rw [neg_neg] at h1 h2
  rw [h1, h2]

private lemma uSeq_left_inv (k : ℕ) : Function.LeftInverse (uInv k) (uSeq k) := by
  induction k with
  | zero => intro p; rfl
  | succ k ih =>
    intro p
    dsimp [uInv, uSeq]
    rw [step_left_inv k, ih]

private lemma uSeq_right_inv (k : ℕ) : Function.RightInverse (uInv k) (uSeq k) := by
  induction k with
  | zero => intro p; rfl
  | succ k ih =>
    intro p
    dsimp [uInv, uSeq]
    rw [ih, step_right_inv k]

private lemma uSeq_differentiable (k : ℕ) : Differentiable ℝ (uSeq k) := by
  induction k with
  | zero => exact differentiable_id
  | succ k ih =>
    exact ((shearH_differentiable _ _).comp (shearV_differentiable _ _)).comp ih

private lemma uInv_measurePreserving (k : ℕ) :
    MeasurePreserving (uInv k) (volume : Measure (Space 2)) volume := by
  induction k with
  | zero => exact MeasurePreserving.id volume
  | succ k ih =>
    exact ih.comp ((shearV_measurePreserving _ _).comp (shearH_measurePreserving _ _))

private lemma uSeq_preserves (k : ℕ) : PreservesImageVolume (uSeq k) :=
  preservesImageVolume_of_inv_mp (uSeq_left_inv k) (uSeq_right_inv k) (uInv_measurePreserving k)

private lemma dist_uSeq_succ (k : ℕ) (p : Space 2) :
    dist (uSeq k p) (uSeq (k + 1) p) ≤ (1 : ℝ) / 2 / 2 ^ k := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  let q := uSeq k p
  have hstep : uSeq (k + 1) p = stepMap k q := rfl
  rw [hstep, Pi.sub_apply, Real.norm_eq_abs]
  have hbound : 2 * δ k = (1 : ℝ) / 2 / 2 ^ k := by
    unfold δ
    rw [div_pow, one_pow]
    ring
  rw [← hbound]
  fin_cases i
  · change |q 0 - (stepMap k q) 0| ≤ 2 * δ k
    simp only [stepMap, Function.comp_apply, shearH, shearV, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hrew : q 0 - (q 0 + 2 * δ k * Real.sin (4 * Real.pi / δ k * (q 1 + 2 * δ k * Real.sin (4 * Real.pi / δ k * q 0)))) =
        -(2 * δ k * Real.sin (4 * Real.pi / δ k * (q 1 + 2 * δ k * Real.sin (4 * Real.pi / δ k * q 0)))) := by ring
    rw [hrew, abs_neg, abs_mul, abs_of_pos (by positivity [δ_pos k])]
    have hsin := Real.abs_sin_le_one (4 * Real.pi / δ k * (q 1 + 2 * δ k * Real.sin (4 * Real.pi / δ k * q 0)))
    nlinarith [δ_pos k]
  · change |q 1 - (stepMap k q) 1| ≤ 2 * δ k
    simp only [stepMap, Function.comp_apply, shearH, shearV, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hrew : q 1 - (q 1 + 2 * δ k * Real.sin (4 * Real.pi / δ k * q 0)) =
        -(2 * δ k * Real.sin (4 * Real.pi / δ k * q 0)) := by ring
    rw [hrew, abs_neg, abs_mul, abs_of_pos (by positivity [δ_pos k])]
    have hsin := Real.abs_sin_le_one (4 * Real.pi / δ k * q 0)
    nlinarith [δ_pos k]

private lemma exists_uniform_limit :
    ∃ f : Space 2 → Space 2,
      Continuous f ∧ TendstoUniformly uSeq f atTop := by
  have hcauchy : ∀ p : Space 2, CauchySeq (fun k => uSeq k p) := fun p =>
    cauchySeq_of_le_geometric_two (C := 1) fun k => dist_uSeq_succ k p
  choose f hf using fun p => CompleteSpace.complete (hcauchy p)
  have hdist : ∀ p : Space 2, ∀ k : ℕ, dist (uSeq k p) (f p) ≤ (1 : ℝ) / 2 ^ k := fun p k =>
    dist_le_of_le_geometric_two_of_tendsto (C := 1) (fun m => dist_uSeq_succ m p) (hf p) k
  have hunif : TendstoUniformly uSeq f atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have htend : Tendsto (fun k : ℕ => (1 : ℝ) / 2 ^ k) atTop (nhds 0) := by
      simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk p => ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
    rw [dist_comm]
    exact lt_of_le_of_lt (hdist p k) h1
  have hcont : Continuous f :=
    hunif.continuous (Filter.Eventually.of_forall fun k => (uSeq_differentiable k).continuous).frequently
  exact ⟨f, hcont, hunif⟩

private def Good (k : ℕ) (v : Space 2 → Space 2) : Prop :=
  ∀ x₀ y₀ : ℝ, x₀ ∈ Icc (-1 / 4 : ℝ) (1 / 4) → y₀ ∈ Icc (-1 / 4 : ℝ) (1 / 4) →
    ∃ a b : ℝ, -1 / 4 ≤ a ∧ a ≤ b ∧ b ≤ 1 / 4 ∧
      (∀ t ∈ Icc a b, |(v ![t, 0]) 0 - x₀| ≤ δ k ∧ |(v ![t, 0]) 1 - y₀| ≤ δ k) ∧
      δ k ≤ |(v ![b, 0]) 0 - (v ![a, 0]) 0|

private lemma good_zero : Good 0 (uSeq 0) := by
  intro x₀ y₀ hx₀ hy₀
  let a : ℝ := max (-1 / 4 : ℝ) (x₀ - 1 / 4)
  let b : ℝ := min (1 / 4 : ℝ) (x₀ + 1 / 4)
  have ha1 : -1 / 4 ≤ a := le_max_left _ _
  have hb2 : b ≤ 1 / 4 := min_le_left _ _
  have hspan : 1 / 4 ≤ b - a := by
    dsimp [a, b]
    by_cases h : 0 ≤ x₀
    · rw [max_eq_right (by linarith [hx₀.1, hx₀.2]), min_eq_left (by linarith [hx₀.1, hx₀.2])]
      linarith [hx₀.2]
    · rw [max_eq_left (by linarith [hx₀.1, hx₀.2]), min_eq_right (by linarith [hx₀.1, hx₀.2])]
      linarith [hx₀.1]
  have hab : a ≤ b := by linarith
  refine ⟨a, b, ha1, hab, hb2, ?_, ?_⟩
  · intro t ht
    simp only [uSeq, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, δ, pow_zero, mul_one]
    have ht_ge : x₀ - 1 / 4 ≤ t := le_trans (le_max_right _ _) ht.1
    have ht_le : t ≤ x₀ + 1 / 4 := le_trans ht.2 (min_le_right _ _)
    constructor
    · rw [abs_sub_le_iff]; constructor <;> linarith
    · rw [zero_sub, abs_neg, abs_le]; constructor <;> linarith [hy₀.1, hy₀.2]
  · simp only [uSeq, id_eq, Matrix.cons_val_zero, δ, pow_zero, mul_one]
    rw [abs_of_nonneg (by linarith)]
    exact hspan

private lemma good_step (k : ℕ) (hk : Good k (uSeq k)) : Good (k + 1) (uSeq (k + 1)) := by
  intro x₀ y₀ hx₀ hy₀
  obtain ⟨a, b, ha1, hab, hb2, hband, hspan⟩ := hk x₀ y₀ hx₀ hy₀
  have hδpos : 0 < δ k := δ_pos k
  have hδ1 : δ (k + 1) = δ k / 2 := δ_succ k
  let ω : ℝ := 4 * Real.pi / δ k
  have hωpos : 0 < ω := by dsimp [ω]; positivity
  let X : ℝ → ℝ := fun t => (uSeq k ![t, 0]) 0
  let Y : ℝ → ℝ := fun t => (uSeq k ![t, 0]) 1
  have hcurve_cont : Continuous (fun t : ℝ => uSeq k ![t, 0]) := by
    have hline : Continuous (fun t : ℝ => (![t, 0] : Space 2)) := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · change Continuous (fun t : ℝ => t); exact continuous_id
      · change Continuous (fun _ : ℝ => (0 : ℝ)); exact continuous_const
    exact (uSeq_differentiable k).continuous.comp hline
  have hXcont : Continuous X := (continuous_apply 0).comp hcurve_cont
  have hYcont : Continuous Y := (continuous_apply 1).comp hcurve_cont
  -- Step 1: Vertical shear V(2*δ k, ω) creates a subinterval [a₂, b₂] ⊆ [a, b]
  have hXspan : 4 * Real.pi / ω ≤ max (X a) (X b) - min (X a) (X b) := by
    have hrew : 4 * Real.pi / ω = δ k := by
      dsimp [ω]
      field_simp [ne_of_gt hδpos, ne_of_gt Real.pi_pos]
    rw [hrew]
    have hmaxmin : max (X a) (X b) - min (X a) (X b) = |X b - X a| := by
      rcases le_total (X a) (X b) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]; ring
    rw [hmaxmin]
    exact hspan
  obtain ⟨x₁, hx₁, x₂, hx₂, hsinx1, hsinx2⟩ := exists_sin_neg_one_and_pos_one hωpos hXspan
  have hIVT_X : Icc (min (X a) (X b)) (max (X a) (X b)) ⊆ X '' Icc a b := by
    rcases le_total (X a) (X b) with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact intermediate_value_Icc hab hXcont.continuousOn
    · rw [min_eq_right h, max_eq_left h]
      exact intermediate_value_Icc' hab hXcont.continuousOn
  obtain ⟨t₁, ht₁, hXt₁⟩ := hIVT_X hx₁
  obtain ⟨t₂, ht₂, hXt₂⟩ := hIVT_X hx₂
  let Y₁ : ℝ → ℝ := fun t => Y t + 2 * δ k * Real.sin (ω * X t)
  have hY₁cont : Continuous Y₁ := by
    unfold Y₁
    exact hYcont.add (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul hXcont)))
  have hY1_t1 : Y₁ t₁ ≤ y₀ - δ (k + 1) := by
    dsimp [Y₁]
    rw [hXt₁, hsinx1]
    have hy1 := (abs_sub_le_iff.mp (hband t₁ ht₁).2).1
    linarith
  have hY1_t2 : y₀ + δ (k + 1) ≤ Y₁ t₂ := by
    dsimp [Y₁]
    rw [hXt₂, hsinx2]
    have hy2 := (abs_sub_le_iff.mp (hband t₂ ht₂).2).2
    linarith
  obtain ⟨a₂, b₂, ha₂_min, ha₂b₂, hb₂_max, hY1_band, hY1_span⟩ :=
    exists_subinterval_crossing_symm hY₁cont (by linarith : y₀ - δ (k + 1) < y₀ + δ (k + 1)) hY1_t1 hY1_t2
  have ha₂_ge : a ≤ a₂ := le_trans (le_min ht₁.1 ht₂.1) ha₂_min
  have hb₂_le : b₂ ≤ b := le_trans hb₂_max (max_le ht₁.2 ht₂.2)
  -- Step 2: Horizontal shear H(2*δ k, ω) creates a subinterval [a₃, b₃] ⊆ [a₂, b₂]
  have hY1span : 4 * Real.pi / ω ≤ max (Y₁ a₂) (Y₁ b₂) - min (Y₁ a₂) (Y₁ b₂) := by
    have hrew : 4 * Real.pi / ω = δ k := by
      dsimp [ω]
      field_simp [ne_of_gt hδpos, ne_of_gt Real.pi_pos]
    rw [hrew]
    have hmaxmin : max (Y₁ a₂) (Y₁ b₂) - min (Y₁ a₂) (Y₁ b₂) = |Y₁ b₂ - Y₁ a₂| := by
      rcases le_total (Y₁ a₂) (Y₁ b₂) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]; ring
    rw [hmaxmin, hY1_span]
    linarith
  obtain ⟨y₁, hy₁, y₂, hy₂, hsiny1, hsiny2⟩ := exists_sin_neg_one_and_pos_one hωpos hY1span
  have hIVT_Y1 : Icc (min (Y₁ a₂) (Y₁ b₂)) (max (Y₁ a₂) (Y₁ b₂)) ⊆ Y₁ '' Icc a₂ b₂ := by
    rcases le_total (Y₁ a₂) (Y₁ b₂) with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact intermediate_value_Icc ha₂b₂ hY₁cont.continuousOn
    · rw [min_eq_right h, max_eq_left h]
      exact intermediate_value_Icc' ha₂b₂ hY₁cont.continuousOn
  obtain ⟨s₁, hs₁, hY1s₁⟩ := hIVT_Y1 hy₁
  obtain ⟨s₂, hs₂, hY1s₂⟩ := hIVT_Y1 hy₂
  let X₂ : ℝ → ℝ := fun t => X t + 2 * δ k * Real.sin (ω * Y₁ t)
  have hX₂cont : Continuous X₂ := by
    unfold X₂
    exact hXcont.add (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul hY₁cont)))
  have hs₁_ab : s₁ ∈ Icc a b := ⟨le_trans ha₂_ge hs₁.1, le_trans hs₁.2 hb₂_le⟩
  have hs₂_ab : s₂ ∈ Icc a b := ⟨le_trans ha₂_ge hs₂.1, le_trans hs₂.2 hb₂_le⟩
  have hX2_s1 : X₂ s₁ ≤ x₀ - δ (k + 1) := by
    dsimp [X₂]
    rw [hY1s₁, hsiny1]
    have hx1 := (abs_sub_le_iff.mp (hband s₁ hs₁_ab).1).1
    linarith
  have hX2_s2 : x₀ + δ (k + 1) ≤ X₂ s₂ := by
    dsimp [X₂]
    rw [hY1s₂, hsiny2]
    have hx2 := (abs_sub_le_iff.mp (hband s₂ hs₂_ab).1).2
    linarith
  obtain ⟨a₃, b₃, ha₃_min, ha₃b₃, hb₃_max, hX2_band, hX2_span⟩ :=
    exists_subinterval_crossing_symm hX₂cont (by linarith : x₀ - δ (k + 1) < x₀ + δ (k + 1)) hX2_s1 hX2_s2
  have ha₃_ge : a₂ ≤ a₃ := le_trans (le_min hs₁.1 hs₂.1) ha₃_min
  have hb₃_le : b₃ ≤ b₂ := le_trans hb₃_max (max_le hs₁.2 hs₂.2)
  have hcoord0 : ∀ t : ℝ, (uSeq (k + 1) ![t, 0]) 0 = X₂ t := fun t => by
    simp [uSeq, stepMap, shearH, shearV, X₂, Y₁, X, Y, ω]
  have hcoord1 : ∀ t : ℝ, (uSeq (k + 1) ![t, 0]) 1 = Y₁ t := fun t => by
    simp [uSeq, stepMap, shearH, shearV, Y₁, X, Y, ω]
  refine ⟨a₃, b₃, le_trans ha1 (le_trans ha₂_ge ha₃_ge), ha₃b₃,
    le_trans hb₃_le (le_trans hb₂_le hb2), ?_, ?_⟩
  · intro t ht
    rw [hcoord0 t, hcoord1 t]
    have hX := hX2_band t ht
    have hY := hY1_band t ⟨le_trans ha₃_ge ht.1, le_trans ht.2 hb₃_le⟩
    constructor
    · rw [abs_sub_le_iff]; constructor <;> linarith [hX.1, hX.2]
    · rw [abs_sub_le_iff]; constructor <;> linarith [hY.1, hY.2]
  · rw [hcoord0 b₃, hcoord0 a₃, hX2_span]
    linarith

private lemma good_all (k : ℕ) : Good k (uSeq k) := by
  induction k with
  | zero => exact good_zero
  | succ k ih => exact good_step k ih

end MO457124Aux

theorem OMA.solution : type_of% @OMA.S_mo_457124.main := by
  open MeasureTheory Set Filter Topology in
  open OMA.S_mo_457124 (Space unitBall PreservesImageVolume) in
  obtain ⟨f, hfcont, hfunif⟩ := MO457124Aux.exists_uniform_limit
  refine ⟨2, by norm_num, MO457124Aux.uSeq, f, ?_, hfunif.tendstoUniformlyOn, ?_⟩
  · intro k
    refine ⟨(MO457124Aux.uSeq_left_inv k).injective.injOn,
      (MO457124Aux.uSeq_differentiable k).differentiableOn,
      MO457124Aux.uSeq_preserves k⟩
  · intro hpres
    let I0 : Set ℝ := Icc (-1 / 4 : ℝ) (1 / 4)
    let Z : Set (Space 2) := Set.univ.pi fun i : Fin 2 => if i = 0 then I0 else {0}
    let S : Set (Space 2) := Set.univ.pi fun _ : Fin 2 => I0
    have hZ_sub : Z ⊆ unitBall 2 := by
      intro p hp
      have hp0 : p 0 ∈ I0 := by simpa [Z] using hp 0 (mem_univ _)
      have hp1 : p 1 = 0 := by simpa [Z] using hp 1 (mem_univ _)
      show ∑ i : Fin 2, (p i) ^ 2 < 1
      rw [Fin.sum_univ_two, hp1]
      have h1 : -1 / 4 ≤ p 0 := hp0.1
      have h2 : p 0 ≤ 1 / 4 := hp0.2
      nlinarith
    have hZ_meas : MeasurableSet Z := by
      refine MeasurableSet.univ_pi fun i => ?_
      fin_cases i
      · simp [I0, measurableSet_Icc]
      · simp
    have hZ_vol : volume Z = 0 := by
      dsimp [Z]
      rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
      simp
    have hS_sub : S ⊆ f '' Z := by
      intro p hp
      have hp0 : p 0 ∈ I0 := hp 0 (mem_univ _)
      have hp1 : p 1 ∈ I0 := hp 1 (mem_univ _)
      have happrox : ∀ k : ℕ, ∃ t ∈ I0, dist (MO457124Aux.uSeq k ![t, 0]) p ≤ MO457124Aux.δ k := by
        intro k
        obtain ⟨a, b, ha1, hab, hb2, hband, -⟩ := MO457124Aux.good_all k (p 0) (p 1) hp0 hp1
        refine ⟨a, ⟨ha1, hab.trans hb2⟩, ?_⟩
        rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (le_of_lt (MO457124Aux.δ_pos k))]
        intro i
        have hba := hband a ⟨le_rfl, hab⟩
        rw [Pi.sub_apply, Real.norm_eq_abs]
        fin_cases i
        · exact hba.1
        · exact hba.2
      choose t htI htdist using happrox
      obtain ⟨tstar, htstarI, φ, hφmono, hφtend⟩ := isCompact_Icc.tendsto_subseq htI
      have hq_mem : (![tstar, 0] : Space 2) ∈ Z := by
        intro i _
        fin_cases i
        · exact htstarI
        · simp
      refine ⟨![tstar, 0], hq_mem, ?_⟩
      have hline_tend : Tendsto (fun n => (![t (φ n), 0] : Space 2)) atTop (nhds ![tstar, 0]) := by
        rw [tendsto_pi_nhds]
        intro i
        fin_cases i
        · exact hφtend
        · exact tendsto_const_nhds
      have hftend : Tendsto (fun n => f ![t (φ n), 0]) atTop (nhds (f ![tstar, 0])) :=
        (hfcont.tendsto _).comp hline_tend
      have hutend : Tendsto (fun n => MO457124Aux.uSeq (φ n) ![t (φ n), 0]) atTop (nhds p) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hδtend : Tendsto (fun n => MO457124Aux.δ (φ n)) atTop (nhds 0) := by
          have h0 : Tendsto MO457124Aux.δ atTop (nhds 0) := by
            unfold MO457124Aux.δ
            have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
              tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
            simpa using hpow.const_mul (1 / 4 : ℝ)
          exact h0.comp hφmono.tendsto_atTop
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hδtend) ε hε
        refine ⟨N, fun n hn => ?_⟩
        have h1 := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (MO457124Aux.δ_pos _)] at h1
        exact lt_of_le_of_lt (htdist (φ n)) h1
      have hdiff_tend :
          Tendsto (fun n => dist (MO457124Aux.uSeq (φ n) ![t (φ n), 0]) (f ![t (φ n), 0])) atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hfunif) ε hε)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hφmono.tendsto_atTop.eventually (Filter.eventually_ge_atTop N0))
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
        exact hN0 (φ n) (hN n hn) ![t (φ n), 0]
      have hdist_eq : dist (f ![tstar, 0]) p = 0 := by
        apply le_antisymm _ dist_nonneg
        have hle_n : ∀ n, dist (f ![tstar, 0]) p ≤
            dist (f ![tstar, 0]) (f ![t (φ n), 0]) +
            dist (f ![t (φ n), 0]) (MO457124Aux.uSeq (φ n) ![t (φ n), 0]) +
            dist (MO457124Aux.uSeq (φ n) ![t (φ n), 0]) p := fun n => by
          calc
            dist (f ![tstar, 0]) p
              ≤ dist (f ![tstar, 0]) (MO457124Aux.uSeq (φ n) ![t (φ n), 0]) +
                  dist (MO457124Aux.uSeq (φ n) ![t (φ n), 0]) p := dist_triangle _ _ _
            _ ≤ (dist (f ![tstar, 0]) (f ![t (φ n), 0]) +
                  dist (f ![t (φ n), 0]) (MO457124Aux.uSeq (φ n) ![t (φ n), 0])) +
                  dist (MO457124Aux.uSeq (φ n) ![t (φ n), 0]) p := by
                gcongr
                exact dist_triangle _ _ _
        have h1 : Tendsto (fun n => dist (f ![tstar, 0]) (f ![t (φ n), 0])) atTop (nhds 0) := by
          simpa [dist_self] using (tendsto_const_nhds (x := f ![tstar, 0])).dist hftend
        have h2 : Tendsto (fun n => dist (f ![t (φ n), 0]) (MO457124Aux.uSeq (φ n) ![t (φ n), 0])) atTop (nhds 0) := by
          simpa only [dist_comm] using hdiff_tend
        have h3 : Tendsto (fun n => dist (MO457124Aux.uSeq (φ n) ![t (φ n), 0]) p) atTop (nhds 0) := by
          simpa [dist_self] using hutend.dist (tendsto_const_nhds (x := p))
        have hrhs : Tendsto (fun n =>
            dist (f ![tstar, 0]) (f ![t (φ n), 0]) +
            dist (f ![t (φ n), 0]) (MO457124Aux.uSeq (φ n) ![t (φ n), 0]) +
            dist (MO457124Aux.uSeq (φ n) ![t (φ n), 0]) p) atTop (nhds (0 + 0 + 0)) :=
          (h1.add h2).add h3
        simpa using ge_of_tendsto' hrhs hle_n
      exact dist_eq_zero.mp hdist_eq
    have hS_vol_pos : 0 < volume S := by
      dsimp [S, I0]
      rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_two, Real.volume_Icc]
      norm_num
    have hfZ_vol : volume (f '' Z) = 0 := by
      have h := (hpres Z hZ_sub hZ_meas.nullMeasurableSet).2
      rw [h, hZ_vol]
    have hle : volume S ≤ volume (f '' Z) := measure_mono hS_sub
    rw [hfZ_vol] at hle
    exact not_lt_of_ge hle hS_vol_pos
