import OMAStatements.S_mo_370506

open MeasureTheory Filter Complex
open scoped Topology ContDiff

noncomputable section

section Proof

def q25 : ContDiffBump (0 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def q32 : ℝ → ℝ := q25.normed volume

def q31 (t : ℝ) : ℝ := q32 t + 2 * q32 (t - 1)

def q29 (d : ℕ) (hd : 1 ≤ d) (x : Fin d → ℝ) : ℝ :=
  q31 (x ⟨0, hd⟩) * ∏ j ∈ Finset.univ.erase ⟨0, hd⟩, q32 (x j)

def q28 (d : ℕ) (hd : 1 ≤ d) : (Fin d → ℝ) → ℝ :=
  convolution (q29 d hd) (fun y => q29 d hd (-y))
    (ContinuousLinearMap.mul ℝ ℝ) volume

def q30 (z : ℂ) : ℂ :=
  ∫ t : ℝ, (q32 t : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ))

def q27 (d : ℕ) (hd : 1 ≤ d) (z : ℂ) : ℂ :=
  ∫ y : Fin d → ℝ, (q29 d hd y : ℂ) * Complex.exp (-Complex.I * z * (y ⟨0, hd⟩ : ℂ))

def q26 (d : ℕ) (hd : 1 ≤ d) (z : ℂ) : ℂ :=
  ∫ x : Fin d → ℝ, (q28 d hd x : ℂ) * Complex.exp (-Complex.I * z * (x ⟨0, hd⟩ : ℂ))

lemma q21 (t : ℝ) : 0 ≤ q32 t := q25.nonneg_normed t

lemma q13 : ContDiff ℝ ∞ q32 := q25.contDiff_normed

lemma q9 : Continuous q32 := q13.continuous

lemma q19 : HasCompactSupport q32 := q25.hasCompactSupport_normed

lemma q10 : Integrable q32 volume :=
  q9.integrable_of_hasCompactSupport q19

lemma q14 : ∫ t : ℝ, q32 t = 1 := q25.integral_normed

lemma q20 : Function.support q32 = Metric.ball (0 : ℝ) (1 / 4) :=
  q25.support_normed_eq

lemma q4 {t : ℝ} (ht : 1 / 4 ≤ |t|) : q32 t = 0 := by
  by_contra hne
  have hmem : t ∈ Function.support q32 := hne
  rw [q20, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  linarith

lemma q0 {t : ℝ} (ht : t ∉ Set.Icc (-2 : ℝ) 2) :
    1 / 4 ≤ |t| ∧ 1 / 4 ≤ |t - 1| := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  constructor
  · rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  · rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith

lemma q17 : ContDiff ℝ ∞ q31 :=
  q13.add (contDiff_const.mul (q13.comp (contDiff_id.sub contDiff_const)))

lemma q2 {t : ℝ} (ht : t ∉ Set.Icc (-2 : ℝ) 2) : q31 t = 0 := by
  obtain ⟨h1, h2⟩ := q0 ht
  simp [q31, q4 h1, q4 h2]

lemma q12 (d : ℕ) (hd : 1 ≤ d) : ContDiff ℝ ∞ (q29 d hd) := by
  refine (q17.comp (contDiff_apply ℝ ℝ (⟨0, hd⟩ : Fin d))).mul ?_
  induction (Finset.univ.erase (⟨0, hd⟩ : Fin d)) using Finset.induction with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simpa [Finset.prod_insert ha] using
      (q13.comp (contDiff_apply ℝ ℝ a)).mul ih

lemma q1 {d : ℕ} {hd : 1 ≤ d} {x : Fin d → ℝ}
    (hx : x ∉ Set.pi Set.univ (fun _ : Fin d => Set.Icc (-2 : ℝ) 2)) : q29 d hd x = 0 := by
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
  obtain ⟨j, hj⟩ := hx
  by_cases hj0 : j = ⟨0, hd⟩
  · subst hj0
    simp [q29, q2 hj]
  · have hmem : j ∈ Finset.univ.erase ⟨0, hd⟩ := Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩
    have hr : q32 (x j) = 0 := q4 (q0 hj).1
    have hprod : (∏ i ∈ Finset.univ.erase ⟨0, hd⟩, q32 (x i)) = 0 :=
      Finset.prod_eq_zero hmem hr
    simp [q29, hprod]

lemma q18 (d : ℕ) (hd : 1 ≤ d) : HasCompactSupport (q29 d hd) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi (fun _ : Fin d => isCompact_Icc (a := (-2 : ℝ)) (b := 2))) ?_
  intro x hx
  by_contra hnot
  exact hx (q1 hnot)

lemma q11 (d : ℕ) (hd : 1 ≤ d) : ContDiff ℝ ∞ (q28 d hd) := by
  have hneg_cont : Continuous (fun y : Fin d → ℝ => q29 d hd (-y)) :=
    (q12 d hd).continuous.comp continuous_neg
  exact (q18 d hd).contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    (q12 d hd) hneg_cont.locallyIntegrable

lemma q15 (d : ℕ) (hd : 1 ≤ d) : HasCompactSupport (q28 d hd) := by
  have hneg_cs : HasCompactSupport (fun y : Fin d → ℝ => q29 d hd (-y)) :=
    (q18 d hd).comp_homeomorph (Homeomorph.neg (Fin d → ℝ))
  exact (q18 d hd).convolution (ContinuousLinearMap.mul ℝ ℝ) hneg_cs

lemma q24 (d : ℕ) (hd : 1 ≤ d) (x : Fin d → ℝ) :
    q28 d hd x = ∫ y : Fin d → ℝ, q29 d hd y * q29 d hd (y - x) := by
  simp only [q28, convolution_def, ContinuousLinearMap.mul_apply', neg_sub]

lemma q16 (d : ℕ) (hd : 1 ≤ d) :
    ∀ (m : ℕ) (x : Fin m → Fin d → ℝ) (c : Fin m → ℂ),
      0 ≤ (∑ j : Fin m, ∑ k : Fin m, c j * star (c k) * (q28 d hd (x j - x k) : ℂ)).re := by
  intro m x c
  have hpair : ∀ j k : Fin m,
      (q28 d hd (x j - x k) : ℂ) =
        ∫ u : Fin d → ℝ, (q29 d hd (u - x j) : ℂ) * (q29 d hd (u - x k) : ℂ) := by
    intro j k
    rw [q24 d hd (x j - x k)]
    have hshift : ∫ u : Fin d → ℝ, q29 d hd (u - x k) * q29 d hd (u - x j) =
        ∫ y : Fin d → ℝ, q29 d hd y * q29 d hd (y - (x j - x k)) := by
      have hsub : ∫ u : Fin d → ℝ, q29 d hd (u - x k) * q29 d hd ((u - x k) - (x j - x k)) =
          ∫ y : Fin d → ℝ, q29 d hd y * q29 d hd (y - (x j - x k)) :=
        integral_sub_right_eq_self
          (fun y => q29 d hd y * q29 d hd (y - (x j - x k))) (x k)
      refine Eq.trans (congrArg (fun φ => ∫ u, φ u) (funext fun u => ?_)) hsub
      have hux : (u - x k) - (x j - x k) = u - x j := by abel
      rw [hux]
    have hint_real : Integrable (fun u : Fin d → ℝ => q29 d hd (u - x k) * q29 d hd (u - x j))
        volume := by
      have hc1 : Continuous (fun u : Fin d → ℝ => q29 d hd (u - x k)) :=
        (q12 d hd).continuous.comp (continuous_id.sub continuous_const)
      have hc2 : Continuous (fun u : Fin d → ℝ => q29 d hd (u - x j)) :=
        (q12 d hd).continuous.comp (continuous_id.sub continuous_const)
      have hcs1 : HasCompactSupport (fun u : Fin d → ℝ => q29 d hd (u - x k)) :=
        (q18 d hd).comp_homeomorph (Homeomorph.subRight (x k))
      exact (hc1.mul hc2).integrable_of_hasCompactSupport hcs1.mul_right
    rw [← hshift, ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint_real]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]
    ring
  have hint : ∀ j k : Fin m, Integrable
      (fun u : Fin d → ℝ =>
        c j * star (c k) * ((q29 d hd (u - x j) : ℂ) * (q29 d hd (u - x k) : ℂ)))
      volume := by
    intro j k
    have hc1 : Continuous (fun u : Fin d → ℝ => (q29 d hd (u - x j) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((q12 d hd).continuous.comp (continuous_id.sub continuous_const))
    have hc2 : Continuous (fun u : Fin d → ℝ => (q29 d hd (u - x k) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((q12 d hd).continuous.comp (continuous_id.sub continuous_const))
    have hcs1 : HasCompactSupport (fun u : Fin d → ℝ => (q29 d hd (u - x j) : ℂ)) :=
      ((q18 d hd).comp_left Complex.ofReal_zero).comp_homeomorph (Homeomorph.subRight (x j))
    exact ((hc1.mul hc2).const_mul _).integrable_of_hasCompactSupport
      (hcs1.mul_right.mul_left)
  have hsum_eq : (∑ j : Fin m, ∑ k : Fin m, c j * star (c k) * (q28 d hd (x j - x k) : ℂ)) =
      ∫ u : Fin d → ℝ, ∑ j : Fin m, ∑ k : Fin m,
        c j * star (c k) * ((q29 d hd (u - x j) : ℂ) * (q29 d hd (u - x k) : ℂ)) := by
    simp_rw [hpair, ← integral_const_mul]
    rw [Finset.sum_congr rfl fun j _ =>
      (integral_finsetSum _ fun k _ => hint j k).symm]
    rw [← integral_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => hint j k]
  have hint_sum : Integrable
      (fun u : Fin d → ℝ => ∑ j : Fin m, ∑ k : Fin m,
        c j * star (c k) * ((q29 d hd (u - x j) : ℂ) * (q29 d hd (u - x k) : ℂ)))
      volume :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k
  rw [hsum_eq, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_sum]
  refine integral_nonneg fun u => ?_
  dsimp only [Complex.reCLM_apply]
  have halg : (∑ j : Fin m, ∑ k : Fin m,
      c j * star (c k) * ((q29 d hd (u - x j) : ℂ) * (q29 d hd (u - x k) : ℂ))) =
      (∑ j : Fin m, c j * (q29 d hd (u - x j) : ℂ)) *
        star (∑ k : Fin m, c k * (q29 d hd (u - x k) : ℂ)) := by
    simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [halg]
  simp only [Complex.star_def, Complex.mul_conj]
  exact Complex.normSq_nonneg _

lemma q23 (d : ℕ) (hd : 1 ≤ d) (z : ℂ) :
    q27 d hd z = (1 + 2 * Complex.exp (-Complex.I * z)) * q30 z := by
  let factor (j : Fin d) (t : ℝ) : ℂ :=
    if j = ⟨0, hd⟩ then (q31 t : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ))
    else (q32 t : ℂ)
  have hprod_eq : ∀ y : Fin d → ℝ,
      (q29 d hd y : ℂ) * Complex.exp (-Complex.I * z * (y ⟨0, hd⟩ : ℂ)) =
      ∏ j : Fin d, factor j (y j) := by
    intro y
    rw [← Finset.mul_prod_erase Finset.univ (fun j => factor j (y j)) (Finset.mem_univ ⟨0, hd⟩)]
    have hf0 : factor ⟨0, hd⟩ (y ⟨0, hd⟩) =
        (q31 (y ⟨0, hd⟩) : ℂ) * Complex.exp (-Complex.I * z * (y ⟨0, hd⟩ : ℂ)) := by
      simp [factor]
    have hferase : (∏ j ∈ Finset.univ.erase ⟨0, hd⟩, factor j (y j)) =
        ∏ j ∈ Finset.univ.erase ⟨0, hd⟩, (q32 (y j) : ℂ) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [factor, Finset.ne_of_mem_erase hj]
    rw [hf0, hferase]
    simp only [q29, Complex.ofReal_mul, Complex.ofReal_prod]
    ring
  have hHF : q27 d hd z = ∏ j : Fin d, ∫ t : ℝ, factor j t := by
    simp only [q27, hprod_eq]
    rw [volume_pi, integral_fintype_prod_eq_prod]
  have hother : ∀ j ∈ Finset.univ, j ≠ (⟨0, hd⟩ : Fin d) → ∫ t : ℝ, factor j t = 1 := by
    intro j _ hj
    simp only [factor, if_neg hj]
    have hcoe : (∫ t : ℝ, (q32 t : ℂ)) = Complex.ofRealCLM (∫ t : ℝ, q32 t) :=
      (Complex.ofRealCLM.integral_comp_comm q10)
    rw [hcoe, q14, Complex.ofRealCLM_apply, Complex.ofReal_one]
  rw [hHF, Finset.prod_eq_single ⟨0, hd⟩ hother (by simp)]
  simp only [factor, ↓reduceIte]
  have hint1 : Integrable (fun t : ℝ => (q32 t : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ))) volume := by
    refine ((Complex.continuous_ofReal.comp q9).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).integrable_of_hasCompactSupport ?_
    exact (q19.comp_left Complex.ofReal_zero).mul_right
  have hint2 : Integrable
      (fun t : ℝ => 2 * (q32 (t - 1) : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ))) volume := by
    refine (((Complex.continuous_ofReal.comp (q9.comp (continuous_id.sub continuous_const))).const_mul 2).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).integrable_of_hasCompactSupport ?_
    exact (((q19.comp_homeomorph (Homeomorph.subRight 1)).comp_left Complex.ofReal_zero).mul_left).mul_right
  have hsplit : (fun t : ℝ => (q31 t : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ))) =
      fun t => (q32 t : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ)) +
        2 * (q32 (t - 1) : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ)) := by
    ext t
    simp only [q31, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hsplit, integral_add hint1 hint2]
  have hshift : (∫ t : ℝ, 2 * (q32 (t - 1) : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ))) =
      2 * Complex.exp (-Complex.I * z) * q30 z := by
    have hsub : (∫ t : ℝ, (q32 (t - 1) : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ))) =
        ∫ u : ℝ, (q32 u : ℂ) * Complex.exp (-Complex.I * z * ((u + 1 : ℝ) : ℂ)) := by
      rw [← integral_sub_right_eq_self
        (fun u : ℝ => (q32 u : ℂ) * Complex.exp (-Complex.I * z * ((u + 1 : ℝ) : ℂ))) 1]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp [sub_add_cancel]
    have hre : (fun u : ℝ => (q32 u : ℂ) * Complex.exp (-Complex.I * z * ((u + 1 : ℝ) : ℂ))) =
        fun u : ℝ => Complex.exp (-Complex.I * z) * ((q32 u : ℂ) * Complex.exp (-Complex.I * z * (u : ℂ))) := by
      ext u
      have hexp : Complex.exp (-Complex.I * z * ((u + 1 : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * z) * Complex.exp (-Complex.I * z * (u : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    have hpull : (∫ t : ℝ, 2 * (q32 (t - 1) : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ))) =
        2 * ∫ t : ℝ, (q32 (t - 1) : ℂ) * Complex.exp (-Complex.I * z * (t : ℂ)) := by
      simp_rw [mul_assoc, integral_const_mul]
    rw [hpull, hsub, hre, integral_const_mul]
    simp only [q30]
    ring
  rw [hshift]
  simp only [q30]
  ring

lemma q7 (d : ℕ) (hd : 1 ≤ d) (z : ℂ) :
    q26 d hd z = q27 d hd z * q27 d hd (-z) := by
  let ψ : (Fin d → ℝ) × (Fin d → ℝ) → ℂ := fun p =>
    (q29 d hd p.2 : ℂ) * (q29 d hd (p.2 - p.1) : ℂ) *
      Complex.exp (-Complex.I * z * (p.1 ⟨0, hd⟩ : ℂ))
  have hψ_cont : Continuous ψ := by
    refine ((Complex.continuous_ofReal.comp ((q12 d hd).continuous.comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp ((q12 d hd).continuous.comp
        (continuous_snd.sub continuous_fst)))).mul ?_
    exact Complex.continuous_exp.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_apply (⟨0, hd⟩ : Fin d)).comp continuous_fst)))
  have hψ_cs : HasCompactSupport ψ := by
    let B2 : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-2 : ℝ) 2)
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_univ_pi fun _ => isCompact_Icc (a := (-4 : ℝ)) (b := 4)).prod
        (isCompact_univ_pi fun _ => isCompact_Icc (a := (-2 : ℝ)) (b := 2))) ?_
    intro p hp
    by_contra hpB
    apply hp
    have hbox : p.2 ∉ B2 ∨ p.2 - p.1 ∉ B2 := by
      by_contra hboth
      push Not at hboth
      apply hpB
      refine ⟨fun j _ => ?_, hboth.1⟩
      have h1 := hboth.1 j (Set.mem_univ j)
      have h2 := hboth.2 j (Set.mem_univ j)
      rw [Set.mem_Icc] at h1 h2 ⊢
      simp only [Pi.sub_apply] at h2
      constructor <;> linarith
    rcases hbox with hy | hyx
    · simp [ψ, q1 hy]
    · simp [ψ, q1 hyx]
  have hψ_int : Integrable ψ (volume.prod volume) :=
    hψ_cont.integrable_of_hasCompactSupport hψ_cs
  have hFF : q26 d hd z = ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ, ψ (x, y) := by
    simp only [q26, q24]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    have hint_y : Integrable (fun y : Fin d → ℝ => q29 d hd y * q29 d hd (y - x)) volume := by
      have hc1 : Continuous (fun y : Fin d → ℝ => q29 d hd y) := (q12 d hd).continuous
      have hc2 : Continuous (fun y : Fin d → ℝ => q29 d hd (y - x)) :=
        (q12 d hd).continuous.comp (continuous_id.sub continuous_const)
      exact (hc1.mul hc2).integrable_of_hasCompactSupport (q18 d hd).mul_right
    have hcoe : Complex.ofRealCLM (∫ y : Fin d → ℝ, q29 d hd y * q29 d hd (y - x)) =
        ∫ y : Fin d → ℝ, Complex.ofRealCLM (q29 d hd y * q29 d hd (y - x)) :=
      (Complex.ofRealCLM.integral_comp_comm hint_y).symm
    change Complex.ofRealCLM (∫ y : Fin d → ℝ, q29 d hd y * q29 d hd (y - x)) *
        Complex.exp (-Complex.I * z * (x ⟨0, hd⟩ : ℂ)) = ∫ y : Fin d → ℝ, ψ (x, y)
    rw [hcoe, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [ψ, Complex.ofRealCLM_apply, Complex.ofReal_mul]
  rw [hFF, integral_integral_swap hψ_int]
  have hinner : ∀ y : Fin d → ℝ, (∫ x : Fin d → ℝ, ψ (x, y)) =
      ((q29 d hd y : ℂ) * Complex.exp (-Complex.I * z * (y ⟨0, hd⟩ : ℂ))) * q27 d hd (-z) := by
    intro y
    have hswap : (∫ x : Fin d → ℝ, ψ (x, y)) =
        ∫ w : Fin d → ℝ,
          ((q29 d hd y : ℂ) * Complex.exp (-Complex.I * z * (y ⟨0, hd⟩ : ℂ))) *
            ((q29 d hd w : ℂ) * Complex.exp (-Complex.I * (-z) * (w ⟨0, hd⟩ : ℂ))) := by
      rw [← integral_sub_left_eq_self
        (fun w : Fin d → ℝ =>
          ((q29 d hd y : ℂ) * Complex.exp (-Complex.I * z * (y ⟨0, hd⟩ : ℂ))) *
            ((q29 d hd w : ℂ) * Complex.exp (-Complex.I * (-z) * (w ⟨0, hd⟩ : ℂ))))
        volume y]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ψ, Pi.sub_apply]
      have hexp : Complex.exp (-Complex.I * z * (y ⟨0, hd⟩ : ℂ)) *
          Complex.exp (-Complex.I * (-z) * ((y ⟨0, hd⟩ - x ⟨0, hd⟩ : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * z * (x ⟨0, hd⟩ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc (q29 d hd y : ℂ) * (q29 d hd (y - x) : ℂ) *
            Complex.exp (-Complex.I * z * (x ⟨0, hd⟩ : ℂ))
          = (q29 d hd y : ℂ) * (q29 d hd (y - x) : ℂ) *
              (Complex.exp (-Complex.I * z * (y ⟨0, hd⟩ : ℂ)) *
                Complex.exp (-Complex.I * (-z) * ((y ⟨0, hd⟩ - x ⟨0, hd⟩ : ℝ) : ℂ))) := by
            rw [hexp]
        _ = ((q29 d hd y : ℂ) * Complex.exp (-Complex.I * z * (y ⟨0, hd⟩ : ℂ))) *
              ((q29 d hd (y - x) : ℂ) *
                Complex.exp (-Complex.I * (-z) * ((y ⟨0, hd⟩ - x ⟨0, hd⟩ : ℝ) : ℂ))) := by
            ring
    rw [hswap, integral_const_mul]
    rfl
  simp_rw [hinner, integral_mul_const]
  rfl

lemma q5 (z : ℂ) : DifferentiableAt ℂ q30 z := by
  let F : ℂ → ℝ → ℂ := fun w t => (q32 t : ℂ) * Complex.exp (-Complex.I * w * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w t =>
    (q32 t : ℂ) * ((-Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * w * (t : ℂ)))
  have hmeas : ∀ w : ℂ, AEStronglyMeasurable (F w) volume := fun w =>
    ((Complex.continuous_ofReal.comp q9).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  have hint0 : Integrable (F z) volume := by
    refine ((Complex.continuous_ofReal.comp q9).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).integrable_of_hasCompactSupport ?_
    exact (q19.comp_left Complex.ofReal_zero).mul_right
  have hmeas' : AEStronglyMeasurable (F' z) volume :=
    ((Complex.continuous_ofReal.comp q9).mul
      ((continuous_const.mul Complex.continuous_ofReal).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).aestronglyMeasurable
  have hbound : ∀ t : ℝ, ∀ w ∈ Metric.ball z 1,
      ‖F' w t‖ ≤ Real.exp (‖z‖ + 1) * q32 t := by
    intro t w hw
    by_cases ht : |t| < 1 / 4
    · have hwnorm : ‖w‖ ≤ ‖z‖ + 1 := by
        have hd : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ ≤ ‖z‖ + 1 := by linarith
      have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith
      have hre : (-Complex.I * w * (t : ℂ)).re ≤ ‖z‖ + 1 := by
        calc (-Complex.I * w * (t : ℂ)).re
            ≤ ‖-Complex.I * w * (t : ℂ)‖ := Complex.re_le_norm _
          _ = ‖w‖ * ‖(t : ℂ)‖ := by simp
          _ ≤ (‖z‖ + 1) * 1 := by gcongr
          _ = ‖z‖ + 1 := by ring
      calc ‖F' w t‖
          = ‖(q32 t : ℂ)‖ * (‖-Complex.I * (t : ℂ)‖ * ‖Complex.exp (-Complex.I * w * (t : ℂ))‖) := by
            simp only [F', norm_mul]
        _ ≤ q32 t * (1 * Real.exp (‖z‖ + 1)) := by
            rw [Complex.norm_real, Real.norm_of_nonneg (q21 t), Complex.norm_exp]
            gcongr
            · exact q21 t
            · simpa using ht1
        _ = Real.exp (‖z‖ + 1) * q32 t := by ring
    · have hrz : q32 t = 0 := q4 (not_lt.mp ht)
      simp [F', hrz]
  have hdiff : ∀ t : ℝ, ∀ w ∈ Metric.ball z 1, HasDerivAt (fun u => F u t) (F' w t) w := by
    intro t w _
    have hid : HasDerivAt (fun u : ℂ => -Complex.I * u * (t : ℂ)) (-Complex.I * (t : ℂ)) w := by
      simpa [mul_assoc] using ((hasDerivAt_id w).const_mul (-Complex.I)).mul_const (t : ℂ)
    simpa [F, F', mul_assoc, mul_left_comm, mul_comm] using (hid.cexp).const_mul (q32 t : ℂ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall hmeas) hint0 hmeas' (Eventually.of_forall hbound)
    (q10.const_mul _) (Eventually.of_forall hdiff)).2.differentiableAt

lemma q6 (s ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    0 < (∫ t : ℝ, (q32 t : ℂ) * Complex.exp (((s : ℂ) + (ε : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ))).re := by
  have hint : Integrable
      (fun t : ℝ => (q32 t : ℂ) * Complex.exp (((s : ℂ) + (ε : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ)))
      volume := by
    refine ((Complex.continuous_ofReal.comp q9).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).integrable_of_hasCompactSupport ?_
    exact (q19.comp_left Complex.ofReal_zero).mul_right
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  have hre_eq : (fun t : ℝ => Complex.reCLM ((q32 t : ℂ) *
      Complex.exp (((s : ℂ) + (ε : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ)))) =
      fun t : ℝ => q32 t * Real.exp (s * t) * Real.cos (Real.pi * t) := by
    ext t
    have hw : ((s : ℂ) + (ε : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ) =
        ((s * t : ℝ) : ℂ) + ((ε * (Real.pi * t) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp only [Complex.reCLM_apply]
    rw [hw]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    rcases hε with rfl | rfl <;> simp [Real.cos_neg, mul_assoc]
  rw [hre_eq]
  let ψ : ℝ → ℝ := fun t => q32 t * Real.exp (s * t) * Real.cos (Real.pi * t)
  have hψ_cont : Continuous ψ :=
    (q9.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hψ_nonneg : 0 ≤ ψ := by
    intro t
    by_cases ht : |t| < 1 / 4
    · have hpi : Real.pi * t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        rw [abs_lt] at ht
        refine ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]
      exact mul_nonneg (mul_nonneg (q21 t) (Real.exp_pos _).le)
        (Real.cos_pos_of_mem_Ioo hpi).le
    · simp [ψ, q4 (not_lt.mp ht)]
  have hψ_cs : HasCompactSupport ψ := (q19.mul_right).mul_right
  have hψ_int : Integrable ψ volume := hψ_cont.integrable_of_hasCompactSupport hψ_cs
  rw [integral_pos_iff_support_of_nonneg hψ_nonneg hψ_int]
  refine hψ_cont.isOpen_support.measure_pos volume ⟨0, ?_⟩
  have h0_mem : (0 : ℝ) ∈ Function.support q32 := by
    rw [q20, Metric.mem_ball, dist_self]
    norm_num
  have hρ0 : q32 0 ≠ 0 := h0_mem
  simp [ψ, hρ0]

lemma q8 :
    let z₀ : ℂ := (Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ)
    q30 z₀ ≠ 0 ∧ q30 (-z₀) ≠ 0 := by
  intro z₀
  constructor
  · have hpos := q6 (-Real.log 2) (-1) (Or.inr rfl)
    have heq : q30 z₀ = ∫ t : ℝ, (q32 t : ℂ) *
        Complex.exp ((((-Real.log 2 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ)) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      have harg : -Complex.I * z₀ * (t : ℂ) =
          (((-Real.log 2 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ) := by
        calc -Complex.I * ((Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ)) * (t : ℂ)
            = -Complex.I * (Real.pi : ℂ) * (t : ℂ) + Complex.I ^ 2 * (Real.log 2 : ℂ) * (t : ℂ) := by ring
          _ = (((-Real.log 2 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ) := by
              rw [Complex.I_sq]
              push_cast
              ring
      dsimp only
      rw [harg]
    rw [heq]
    intro hz
    rw [hz, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  · have hpos := q6 (Real.log 2) 1 (Or.inl rfl)
    have heq : q30 (-z₀) = ∫ t : ℝ, (q32 t : ℂ) *
        Complex.exp ((((Real.log 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ)) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      have harg : -Complex.I * (-z₀) * (t : ℂ) =
          (((Real.log 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ) := by
        calc -Complex.I * -((Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ)) * (t : ℂ)
            = Complex.I * (Real.pi : ℂ) * (t : ℂ) - Complex.I ^ 2 * (Real.log 2 : ℂ) * (t : ℂ) := by ring
          _ = (((Real.log 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * (Real.pi : ℂ)) * (t : ℂ) := by
              rw [Complex.I_sq]
              push_cast
              ring
      dsimp only
      rw [harg]
    rw [heq]
    intro hz
    rw [hz, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos

def q22 (E : Type*) [MeasurableSpace E] [AddCommGroup E]
    [MeasurableAdd₂ E] [MeasurableNeg E] : E × E ≃ᵐ E × E where
  toFun p := (p.1, p.2 - p.1)
  invFun p := (p.1, p.1 + p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
  measurable_invFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)

lemma q3 {E : Type*} [MeasurableSpace E] [AddCommGroup E]
    [MeasurableAdd₂ E] [MeasurableNeg E] {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant] :
    MeasurePreserving (q22 E) (μ.prod μ) (μ.prod μ) := by
  refine ⟨(q22 E).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (q22 E).measurable hs,
    Measure.prod_apply ((q22 E).measurable hs), Measure.prod_apply hs]
  refine lintegral_congr fun y => ?_
  have hpre : Prod.mk y ⁻¹' (q22 E ⁻¹' s) =
      (fun x : E => x - y) ⁻¹' (Prod.mk y ⁻¹' s) := by
    ext x; rfl
  rw [hpre, (measurePreserving_sub_right μ y).measure_preimage (hs.preimage measurable_prodMk_left).nullMeasurableSet]

end Proof
end

theorem OMA.solution : type_of% @OMA.S_mo_370506.main := by
  intro d hd
  refine ⟨q28 d hd, q11 d hd, q15 d hd, q16 d hd, ?_⟩
  rintro ⟨g, hg_int, hg_cs, hg_conv⟩
  let i₀ : Fin d := ⟨0, hd⟩
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ tsupport g, |x i₀| ≤ M := by
    by_cases hne : (tsupport g).Nonempty
    · obtain ⟨x₀, hx₀, hmax⟩ := hg_cs.isCompact.exists_isMaxOn hne
        (continuous_abs.comp (continuous_apply i₀)).continuousOn
      exact ⟨max (|x₀ i₀|) 0, le_max_right _ _, fun x hx => le_trans (hmax hx) (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
  obtain ⟨M, hM0, hM⟩ := hbdd
  let G : ℂ → ℂ := fun z => ∫ x : Fin d → ℝ, g x * Complex.exp (-Complex.I * z * (x i₀ : ℂ))
  have hG_int : ∀ z : ℂ,
      Integrable (fun x : Fin d → ℝ => g x * Complex.exp (-Complex.I * z * (x i₀ : ℂ))) volume := by
    intro z
    refine Integrable.mono' (hg_int.norm.const_mul (Real.exp (‖z‖ * M))) ?_ ?_
    · exact hg_int.aestronglyMeasurable.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i₀)))).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ tsupport g
      · have hre : (-Complex.I * z * (x i₀ : ℂ)).re ≤ ‖z‖ * M := by
          calc (-Complex.I * z * (x i₀ : ℂ)).re
              ≤ ‖-Complex.I * z * (x i₀ : ℂ)‖ := Complex.re_le_norm _
            _ = ‖z‖ * ‖(x i₀ : ℂ)‖ := by simp
            _ ≤ ‖z‖ * M := by
              gcongr
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact hM x hx
        rw [norm_mul, Complex.norm_exp]
        rw [mul_comm (Real.exp (‖z‖ * M))]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg _)
      · have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hgx]
  have hG_sq : ∀ z : ℂ, G z ^ 2 = q26 d hd z := by
    intro z
    let ψg : (Fin d → ℝ) → ℂ := fun x => g x * Complex.exp (-Complex.I * z * (x i₀ : ℂ))
    have hψg_int : Integrable ψg volume := hG_int z
    have hprod_int : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => ψg p.1 * ψg p.2)
        (volume.prod volume) := hψg_int.mul_prod hψg_int
    have hshear_int : Integrable
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) => ψg p.1 * ψg (p.2 - p.1))
        (volume.prod volume) :=
      ((q3 (μ := (volume : Measure (Fin d → ℝ)))).integrable_comp_emb
        (q22 (Fin d → ℝ)).measurableEmbedding).mpr hprod_int
    calc G z ^ 2
        = G z * G z := sq _
      _ = ∫ p : (Fin d → ℝ) × (Fin d → ℝ), ψg p.1 * ψg p.2 :=
          (integral_prod_mul ψg ψg).symm
      _ = ∫ p : (Fin d → ℝ) × (Fin d → ℝ), ψg p.1 * ψg (p.2 - p.1) :=
          ((q3 (μ := (volume : Measure (Fin d → ℝ)))).integral_comp'
            (fun p => ψg p.1 * ψg p.2)).symm
      _ = ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ, ψg y * ψg (x - y) :=
          integral_prod_symm _ hshear_int
      _ = q26 d hd z := by
          simp only [q26]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          have hexp_eq : (fun y : Fin d → ℝ => ψg y * ψg (x - y)) =
              fun y => (g y * g (x - y)) * Complex.exp (-Complex.I * z * (x i₀ : ℂ)) := by
            ext y
            simp only [ψg]
            have hexp : Complex.exp (-Complex.I * z * (y i₀ : ℂ)) *
                Complex.exp (-Complex.I * z * ((x - y) i₀ : ℂ)) =
                Complex.exp (-Complex.I * z * (x i₀ : ℂ)) := by
              rw [← Complex.exp_add]
              congr 1
              simp only [Pi.sub_apply]
              push_cast
              ring
            calc (g y * Complex.exp (-Complex.I * z * (y i₀ : ℂ))) *
                  (g (x - y) * Complex.exp (-Complex.I * z * ((x - y) i₀ : ℂ)))
                = (g y * g (x - y)) *
                    (Complex.exp (-Complex.I * z * (y i₀ : ℂ)) *
                      Complex.exp (-Complex.I * z * ((x - y) i₀ : ℂ))) := by ring
              _ = (g y * g (x - y)) * Complex.exp (-Complex.I * z * (x i₀ : ℂ)) := by rw [hexp]
          rw [hexp_eq, integral_mul_const, hg_conv x]
  let z₀ : ℂ := (Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ)
  have hG_diff : DifferentiableAt ℂ G z₀ := by
    let FG : ℂ → (Fin d → ℝ) → ℂ := fun w x => g x * Complex.exp (-Complex.I * w * (x i₀ : ℂ))
    let FG' : ℂ → (Fin d → ℝ) → ℂ := fun w x =>
      g x * ((-Complex.I * (x i₀ : ℂ)) * Complex.exp (-Complex.I * w * (x i₀ : ℂ)))
    have hmeas : ∀ w : ℂ, AEStronglyMeasurable (FG w) volume := fun w =>
      (hG_int w).aestronglyMeasurable
    have hmeas' : AEStronglyMeasurable (FG' z₀) volume :=
      hg_int.aestronglyMeasurable.mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i₀))).mul
          (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i₀))))).aestronglyMeasurable
    have hbound : ∀ x : Fin d → ℝ, ∀ w ∈ Metric.ball z₀ 1,
        ‖FG' w x‖ ≤ (M * Real.exp ((‖z₀‖ + 1) * M)) * ‖g x‖ := by
      intro x w hw
      by_cases hx : x ∈ tsupport g
      · have hwnorm : ‖w‖ ≤ ‖z₀‖ + 1 := by
          have hd : ‖w - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          calc ‖w‖ = ‖(w - z₀) + z₀‖ := by ring_nf
            _ ≤ ‖w - z₀‖ + ‖z₀‖ := norm_add_le _ _
            _ ≤ ‖z₀‖ + 1 := by linarith
        have hxM : ‖(x i₀ : ℂ)‖ ≤ M := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact hM x hx
        have hre : (-Complex.I * w * (x i₀ : ℂ)).re ≤ (‖z₀‖ + 1) * M := by
          calc (-Complex.I * w * (x i₀ : ℂ)).re
              ≤ ‖-Complex.I * w * (x i₀ : ℂ)‖ := Complex.re_le_norm _
            _ = ‖w‖ * ‖(x i₀ : ℂ)‖ := by simp
            _ ≤ (‖z₀‖ + 1) * M := by gcongr
        calc ‖FG' w x‖
            = ‖g x‖ * (‖-Complex.I * (x i₀ : ℂ)‖ * ‖Complex.exp (-Complex.I * w * (x i₀ : ℂ))‖) := by
              simp only [FG', norm_mul]
          _ ≤ ‖g x‖ * (M * Real.exp ((‖z₀‖ + 1) * M)) := by
              rw [Complex.norm_exp]
              gcongr
              simpa using hxM
          _ = (M * Real.exp ((‖z₀‖ + 1) * M)) * ‖g x‖ := by ring
      · have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [FG', hgx]
    have hdiff : ∀ x : Fin d → ℝ, ∀ w ∈ Metric.ball z₀ 1, HasDerivAt (fun u => FG u x) (FG' w x) w := by
      intro x w _
      have hid : HasDerivAt (fun u : ℂ => -Complex.I * u * (x i₀ : ℂ)) (-Complex.I * (x i₀ : ℂ)) w := by
        simpa [mul_assoc] using ((hasDerivAt_id w).const_mul (-Complex.I)).mul_const (x i₀ : ℂ)
      simpa [FG, FG', mul_assoc, mul_left_comm, mul_comm] using (hid.cexp).const_mul (g x)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ one_pos)
      (Eventually.of_forall hmeas) (hG_int z₀) hmeas' (Eventually.of_forall hbound)
      (hg_int.norm.const_mul _) (Eventually.of_forall hdiff)).2.differentiableAt
  have hexp_neg : Complex.exp (-Complex.I * z₀) = -(1 / 2 : ℂ) := by
    have harg : -Complex.I * z₀ = (-(Real.log 2 : ℂ)) + (-(Real.pi * Complex.I)) := by
      calc -Complex.I * ((Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ))
          = Complex.I ^ 2 * (Real.log 2 : ℂ) - (Real.pi : ℂ) * Complex.I := by ring
        _ = (-(Real.log 2 : ℂ)) + (-(Real.pi * Complex.I)) := by
            rw [Complex.I_sq]; ring
    rw [harg, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by norm_num),
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hexp_pos : Complex.exp (Complex.I * z₀) = -2 := by
    have harg : Complex.I * z₀ = (Real.log 2 : ℂ) + (Real.pi : ℂ) * Complex.I := by
      calc Complex.I * ((Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ))
          = -(Complex.I ^ 2) * (Real.log 2 : ℂ) + (Real.pi : ℂ) * Complex.I := by ring
        _ = (Real.log 2 : ℂ) + (Real.pi : ℂ) * Complex.I := by
            rw [Complex.I_sq]; ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num), Complex.exp_pi_mul_I]
    norm_num
  have ha0 : (1 + 2 * Complex.exp (-Complex.I * z₀)) = 0 := by
    rw [hexp_neg]
    norm_num
  have hF0 : q26 d hd z₀ = 0 := by
    rw [q7, q23, ha0, zero_mul, zero_mul]
  have hGz0 : G z₀ = 0 := by
    have hsq : G z₀ ^ 2 = 0 := by rw [hG_sq, hF0]
    exact sq_eq_zero_iff.mp hsq
  have hd_G2 : HasDerivAt (fun z => G z ^ 2) 0 z₀ := by
    have hmul : HasDerivAt (fun z => G z * G z) (deriv G z₀ * G z₀ + G z₀ * deriv G z₀) z₀ :=
      hG_diff.hasDerivAt.mul hG_diff.hasDerivAt
    have hzero : deriv G z₀ * G z₀ + G z₀ * deriv G z₀ = 0 := by simp [hGz0]
    simpa [sq, hzero] using hmul
  have hd_F : HasDerivAt (q26 d hd)
      (Complex.I * (q30 z₀ * ((1 + 2 * Complex.exp (Complex.I * z₀)) * q30 (-z₀)))) z₀ := by
    have hFeq : q26 d hd = fun z =>
        (1 + 2 * Complex.exp (-Complex.I * z)) *
          (q30 z * ((1 + 2 * Complex.exp (Complex.I * z)) * q30 (-z))) := by
      ext z
      rw [q7, q23, q23]
      simp only [mul_neg]
      ring
    rw [hFeq]
    have ha_deriv : HasDerivAt (fun z => 1 + 2 * Complex.exp (-Complex.I * z)) Complex.I z₀ := by
      have hid : HasDerivAt (fun z : ℂ => -Complex.I * z) (-Complex.I) z₀ := by
        simpa using (hasDerivAt_id z₀).const_mul (-Complex.I)
      have hc := ((hid.cexp).const_mul (2 : ℂ)).const_add (1 : ℂ)
      have hval : 2 * (Complex.exp (-Complex.I * z₀) * -Complex.I) = Complex.I := by
        rw [hexp_neg]
        ring
      exact hc.congr_deriv hval
    have hb_diff : DifferentiableAt ℂ
        (fun z => q30 z * ((1 + 2 * Complex.exp (Complex.I * z)) * q30 (-z))) z₀ := by
      refine (q5 z₀).mul ?_
      refine DifferentiableAt.mul ?_ ?_
      · exact (differentiableAt_const _).add
          ((differentiableAt_const _).mul ((differentiableAt_id.const_mul Complex.I).cexp))
      · exact (q5 (-z₀)).comp z₀ differentiableAt_id.neg
    have hprod := ha_deriv.mul hb_diff.hasDerivAt
    have hval2 : Complex.I * (q30 z₀ * ((1 + 2 * Complex.exp (Complex.I * z₀)) * q30 (-z₀))) +
        (1 + 2 * Complex.exp (-Complex.I * z₀)) *
          deriv (fun z => q30 z * ((1 + 2 * Complex.exp (Complex.I * z)) * q30 (-z))) z₀ =
        Complex.I * (q30 z₀ * ((1 + 2 * Complex.exp (Complex.I * z₀)) * q30 (-z₀))) := by
      rw [ha0, zero_mul, add_zero]
    exact hval2 ▸ hprod
  have hFeqG : q26 d hd = fun z => G z ^ 2 := funext fun z => (hG_sq z).symm
  rw [hFeqG] at hd_F
  have heq0 : Complex.I * (q30 z₀ * ((1 + 2 * Complex.exp (Complex.I * z₀)) * q30 (-z₀))) = 0 :=
    hd_F.unique hd_G2
  obtain ⟨hphi1, hphi2⟩ := q8
  have hb3 : 1 + 2 * Complex.exp (Complex.I * z₀) ≠ 0 := by
    rw [hexp_pos]
    norm_num
  rcases mul_eq_zero.mp heq0 with hI | hrest
  · exact Complex.I_ne_zero hI
  · rcases mul_eq_zero.mp hrest with h1 | hrest2
    · exact hphi1 h1
    · rcases mul_eq_zero.mp hrest2 with h3 | h2
      · exact hb3 h3
      · exact hphi2 h2
