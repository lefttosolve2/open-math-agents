import OMAStatements.S_mo_80189

open OMA.S_mo_80189
open scoped Classical

namespace Aux80189

abbrev SP := IsSmoothPer

lemma one_le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
  simp

lemma SP.contDiff {f : ℝ × ℝ → ℝ} (h : SP f) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := h.1

lemma SP.differentiable {f : ℝ × ℝ → ℝ} (h : SP f) : Differentiable ℝ f := h.1.differentiable one_le_top

lemma SP.continuous {f : ℝ × ℝ → ℝ} (h : SP f) : Continuous f := h.1.continuous

lemma SP.cont_dir {f : ℝ × ℝ → ℝ} (h : SP f) (v : ℝ × ℝ) : Continuous fun x => fderiv ℝ f x v :=
  (h.1.continuous_fderiv one_le_top).clm_apply continuous_const

lemma sp_add {f g : ℝ × ℝ → ℝ} (hf : SP f) (hg : SP g) : SP (f + g) :=
  ⟨hf.1.add hg.1, fun x y => by simp [hf.2.1, hg.2.1], fun x y => by simp [hf.2.2, hg.2.2]⟩

lemma sp_smul (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : SP f) : SP (c • f) :=
  ⟨hf.1.const_smul c, fun x y => by simp [hf.2.1], fun x y => by simp [hf.2.2]⟩

lemma sp_mul {f g : ℝ × ℝ → ℝ} (hf : SP f) (hg : SP g) : SP (f * g) :=
  ⟨hf.1.mul hg.1, fun x y => by simp [hf.2.1, hg.2.1], fun x y => by simp [hf.2.2, hg.2.2]⟩

lemma sp_const (c : ℝ) : SP (fun _ => c) :=
  ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩

lemma sp_sin1 : SP (fun x : ℝ × ℝ => Real.sin (2 * Real.pi * x.1)) := by
  refine ⟨?_, fun x y => ?_, fun x y => rfl⟩
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
  · have : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
    simp only [this, Real.sin_add_two_pi]

lemma sp_sin2 : SP (fun x : ℝ × ℝ => Real.sin (2 * Real.pi * x.2)) := by
  refine ⟨?_, fun x y => rfl, fun x y => ?_⟩
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  · have : 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi := by ring
    simp only [this, Real.sin_add_two_pi]

lemma sp_cos1 : SP (fun x : ℝ × ℝ => Real.cos (2 * Real.pi * x.1)) := by
  refine ⟨?_, fun x y => ?_, fun x y => rfl⟩
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
  · have : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
    simp only [this, Real.cos_add_two_pi]

lemma sp_cos2 : SP (fun x : ℝ × ℝ => Real.cos (2 * Real.pi * x.2)) := by
  refine ⟨?_, fun x y => rfl, fun x y => ?_⟩
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  · have : 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi := by ring
    simp only [this, Real.cos_add_two_pi]

/-- the base point -/
noncomputable def pt : ℝ × ℝ := (1 / 2, 1 / 2)

/-- the unit square -/
def S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

lemma S_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc

lemma intS {u : ℝ × ℝ → ℝ} (hu : Continuous u) : MeasureTheory.IntegrableOn u S :=
  hu.continuousOn.integrableOn_compact S_compact

/-- the counterexample derivation `D a b = b(p) ∂₁ a (p) + ∫_S b ∂₂ a` -/
noncomputable def D0 (f g : ℝ × ℝ → ℝ) : ℝ :=
  g pt * fderiv ℝ f pt (1, 0) + ∫ x in S, g x * fderiv ℝ f x (0, 1)

lemma fd_add {f g : ℝ × ℝ → ℝ} (hf : SP f) (hg : SP g) (x : ℝ × ℝ) :
    fderiv ℝ (f + g) x = fderiv ℝ f x + fderiv ℝ g x :=
  fderiv_add (hf.differentiable x) (hg.differentiable x)

lemma fd_smul (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : SP f) (x : ℝ × ℝ) :
    fderiv ℝ (c • f) x = c • fderiv ℝ f x :=
  fderiv_const_smul (hf.differentiable x) c

lemma fd_mul {f g : ℝ × ℝ → ℝ} (hf : SP f) (hg : SP g) (x : ℝ × ℝ) :
    fderiv ℝ (f * g) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
  fderiv_mul (hf.differentiable x) (hg.differentiable x)

lemma D0_add_left {f f' g : ℝ × ℝ → ℝ} (hf : SP f) (hf' : SP f') (hg : SP g) :
    D0 (f + f') g = D0 f g + D0 f' g := by
  unfold D0
  simp only [fd_add hf hf', add_apply, mul_add]
  have i1 : MeasureTheory.IntegrableOn (fun x => g x * fderiv ℝ f x (0, 1)) S :=
    intS (hg.continuous.mul (hf.cont_dir _))
  have i2 : MeasureTheory.IntegrableOn (fun x => g x * fderiv ℝ f' x (0, 1)) S :=
    intS (hg.continuous.mul (hf'.cont_dir _))
  rw [MeasureTheory.integral_add i1 i2]
  ring

lemma D0_smul_left (c : ℝ) {f g : ℝ × ℝ → ℝ} (hf : SP f) :
    D0 (c • f) g = c * D0 f g := by
  unfold D0
  simp only [fd_smul c hf, smul_apply, smul_eq_mul]
  have e : ∀ x, g x * (c * fderiv ℝ f x (0, 1)) = c * (g x * fderiv ℝ f x (0, 1)) := fun x => by ring
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul]
  ring

lemma D0_add_right {f g g' : ℝ × ℝ → ℝ} (hf : SP f) (hg : SP g) (hg' : SP g') :
    D0 f (g + g') = D0 f g + D0 f g' := by
  unfold D0
  simp only [Pi.add_apply, add_mul]
  have i1 : MeasureTheory.IntegrableOn (fun x => g x * fderiv ℝ f x (0, 1)) S :=
    intS (hg.continuous.mul (hf.cont_dir _))
  have i2 : MeasureTheory.IntegrableOn (fun x => g' x * fderiv ℝ f x (0, 1)) S :=
    intS (hg'.continuous.mul (hf.cont_dir _))
  rw [MeasureTheory.integral_add i1 i2]
  ring

lemma D0_smul_right (c : ℝ) {f g : ℝ × ℝ → ℝ} :
    D0 f (c • g) = c * D0 f g := by
  unfold D0
  simp only [Pi.smul_apply, smul_eq_mul]
  have e : ∀ x, c * g x * fderiv ℝ f x (0, 1) = c * (g x * fderiv ℝ f x (0, 1)) := fun x => by ring
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul]
  ring

lemma D0_leibniz {f g h : ℝ × ℝ → ℝ} (hf : SP f) (hg : SP g) (hh : SP h) :
    D0 (f * g) h = D0 g (h * f) + D0 f (g * h) := by
  unfold D0
  simp only [fd_mul hf hg, add_apply, smul_apply, smul_eq_mul,
    Pi.mul_apply]
  have e : ∀ x, h x * (f x * fderiv ℝ g x (0, 1) + g x * fderiv ℝ f x (0, 1)) =
      (h x * f x) * fderiv ℝ g x (0, 1) + (g x * h x) * fderiv ℝ f x (0, 1) := fun x => by ring
  simp_rw [e]
  have i1 : MeasureTheory.IntegrableOn (fun x => (h x * f x) * fderiv ℝ g x (0, 1)) S :=
    intS ((hh.continuous.mul hf.continuous).mul (hg.cont_dir _))
  have i2 : MeasureTheory.IntegrableOn (fun x => (g x * h x) * fderiv ℝ f x (0, 1)) S :=
    intS ((hg.continuous.mul hh.continuous).mul (hf.cont_dir _))
  rw [MeasureTheory.integral_add i1 i2]
  ring

lemma norm_val_le {g : ℝ × ℝ → ℝ} {k : ℕ} {N : ℝ} (hN : Bd k g N) (x : ℝ × ℝ) : ‖g x‖ ≤ N := by
  have := hN 0 (Nat.zero_le _) x
  rwa [norm_iteratedFDeriv_zero] at this

lemma norm_fd_le {f : ℝ × ℝ → ℝ} {M : ℝ} (hM : Bd 1 f M) (x v : ℝ × ℝ) :
    ‖fderiv ℝ f x v‖ ≤ M * ‖v‖ := by
  have := hM 1 le_rfl x
  rw [norm_iteratedFDeriv_one] at this
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right this (norm_nonneg _))

lemma D0_bound {f g : ℝ × ℝ → ℝ} {M N : ℝ} (hM : Bd 1 f M) (hN : Bd 1 g N) :
    |D0 f g| ≤ (1 + MeasureTheory.volume.real S) * M * N := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) 0)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 (Nat.zero_le _) 0)
  have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hS : MeasureTheory.volume S < ⊤ := S_compact.measure_lt_top
  have h1 : |g pt * fderiv ℝ f pt (1, 0)| ≤ N * M := by
    rw [← Real.norm_eq_abs, norm_mul]
    have a1 := norm_val_le hN pt
    have a2 := norm_fd_le hM pt (1, 0)
    rw [h10, mul_one] at a2
    exact mul_le_mul a1 a2 (norm_nonneg _) hN0
  have h2 : ‖∫ x in S, g x * fderiv ℝ f x (0, 1)‖ ≤ N * M * MeasureTheory.volume.real S := by
    refine MeasureTheory.norm_setIntegral_le_of_norm_le_const hS (fun x _ => ?_)
    rw [norm_mul]
    have a1 := norm_val_le hN x
    have a2 := norm_fd_le hM x (0, 1)
    rw [h01, mul_one] at a2
    exact mul_le_mul a1 a2 (norm_nonneg _) hN0
  unfold D0
  rw [← Real.norm_eq_abs] at h1 ⊢
  calc ‖g pt * fderiv ℝ f pt (1, 0) + ∫ x in S, g x * fderiv ℝ f x (0, 1)‖
      ≤ ‖g pt * fderiv ℝ f pt (1, 0)‖ + ‖∫ x in S, g x * fderiv ℝ f x (0, 1)‖ := norm_add_le _ _
    _ ≤ N * M + N * M * MeasureTheory.volume.real S := by
        have : ‖g pt * fderiv ℝ f pt (1, 0)‖ ≤ N * M := by rwa [Real.norm_eq_abs]
        linarith
    _ = (1 + MeasureTheory.volume.real S) * M * N := by ring


noncomputable def a1 : ℝ × ℝ → ℝ := fun x => Real.sin (2 * Real.pi * x.1)
noncomputable def a2 : ℝ × ℝ → ℝ := fun x => Real.sin (2 * Real.pi * x.2)
noncomputable def w2 : ℝ × ℝ → ℝ := fun x => 2 * Real.pi * Real.cos (2 * Real.pi * x.2)
noncomputable def psi : ℝ × ℝ → ℝ := fun x => 2 + Real.cos (2 * Real.pi * x.1) + Real.cos (2 * Real.pi * x.2)
noncomputable def cc : ℝ × ℝ → ℝ :=
  fun x => (1 - Real.cos (2 * Real.pi * x.1)) * (1 - Real.cos (2 * Real.pi * x.2))

lemma sp_a1 : SP a1 := sp_sin1
lemma sp_a2 : SP a2 := sp_sin2

lemma sp_w2 : SP w2 := by
  have : w2 = (2 * Real.pi) • (fun x : ℝ × ℝ => Real.cos (2 * Real.pi * x.2)) := by
    funext x
    simp [w2]
  rw [this]
  exact sp_smul _ sp_cos2

lemma sp_psi : SP psi := by
  have : psi = (fun _ => (2 : ℝ)) + (fun x : ℝ × ℝ => Real.cos (2 * Real.pi * x.1)) +
      (fun x : ℝ × ℝ => Real.cos (2 * Real.pi * x.2)) := by
    funext x
    simp [psi]
  rw [this]
  exact sp_add (sp_add (sp_const 2) sp_cos1) sp_cos2

lemma sp_cc : SP cc := by
  have : cc = ((fun _ => (1 : ℝ)) + (-1 : ℝ) • (fun x : ℝ × ℝ => Real.cos (2 * Real.pi * x.1))) *
      ((fun _ => (1 : ℝ)) + (-1 : ℝ) • (fun x : ℝ × ℝ => Real.cos (2 * Real.pi * x.2))) := by
    funext x
    simp [cc]
    ring
  rw [this]
  exact sp_mul (sp_add (sp_const 1) (sp_smul _ sp_cos1)) (sp_add (sp_const 1) (sp_smul _ sp_cos2))

lemma fd_a1 (x v : ℝ × ℝ) : fderiv ℝ a1 x v = (2 * Real.pi * Real.cos (2 * Real.pi * x.1)) * v.1 := by
  have h : HasFDerivAt (fun y : ℝ × ℝ => 2 * Real.pi * y.1)
      ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) x := (hasFDerivAt_fst).const_mul (2 * Real.pi)
  have h2 := h.sin
  show fderiv ℝ (fun y : ℝ × ℝ => Real.sin (2 * Real.pi * y.1)) x v = _
  rw [h2.fderiv]
  simp
  ring

lemma fd_a2 (x v : ℝ × ℝ) : fderiv ℝ a2 x v = (2 * Real.pi * Real.cos (2 * Real.pi * x.2)) * v.2 := by
  have h : HasFDerivAt (fun y : ℝ × ℝ => 2 * Real.pi * y.2)
      ((2 * Real.pi) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := (hasFDerivAt_snd).const_mul (2 * Real.pi)
  have h2 := h.sin
  show fderiv ℝ (fun y : ℝ × ℝ => Real.sin (2 * Real.pi * y.2)) x v = _
  rw [h2.fderiv]
  simp
  ring

lemma per_fract {f : ℝ × ℝ → ℝ} (hf : SP f) (x : ℝ × ℝ) : f x = f (Int.fract x.1, Int.fract x.2) := by
  have h1 : ∀ y : ℝ, Function.Periodic (fun t : ℝ => f (t, y)) 1 := fun y t => hf.2.1 t y
  have h2 : ∀ t : ℝ, Function.Periodic (fun y : ℝ => f (t, y)) 1 := fun t y => hf.2.2 t y
  have e1 : f (x.1, x.2) = f (Int.fract x.1, x.2) := by
    have := (h1 x.2).sub_int_mul_eq (x := x.1) ⌊x.1⌋
    simp only [mul_one] at this
    rw [Int.fract, this]
  have e2 : f (Int.fract x.1, x.2) = f (Int.fract x.1, Int.fract x.2) := by
    have := (h2 (Int.fract x.1)).sub_int_mul_eq (x := x.2) ⌊x.2⌋
    simp only [mul_one] at this
    have e : Int.fract x.2 = x.2 - ⌊x.2⌋ := rfl
    rw [e]
    exact this.symm
  exact e1.trans e2

lemma zero_of_integral_zero {u : ℝ × ℝ → ℝ} (hu : Continuous u) (h0 : ∀ x, 0 ≤ u x)
    (hI : ∫ x in S, u x = 0) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, u x = 0 := by
  intro x0 hx0
  by_contra hne
  have hpos : 0 < u x0 := lt_of_le_of_ne (h0 x0) (Ne.symm hne)
  set U : Set (ℝ × ℝ) := (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ∩ {y | 0 < u y} with hU
  have hUo : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_const hu)
  have hUpos : 0 < MeasureTheory.volume U := hUo.measure_pos _ ⟨x0, hx0, hpos⟩
  have hsub : U ⊆ Function.support u ∩ S := by
    intro y hy
    refine ⟨ne_of_gt hy.2, ?_⟩
    obtain ⟨⟨h1, h2⟩, -⟩ := hy
    exact ⟨⟨h1.1.le, h1.2.le⟩, ⟨h2.1.le, h2.2.le⟩⟩
  have hpos2 : 0 < MeasureTheory.volume (Function.support u ∩ S) := lt_of_lt_of_le hUpos (MeasureTheory.measure_mono hsub)
  have := (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae (MeasureTheory.ae_of_all _ h0) (intS hu)).2 hpos2
  rw [hI] at this
  exact lt_irrefl _ this

lemma psi_pos {x : ℝ × ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (hne : x ≠ pt) : 0 < psi x := by
  by_contra hle
  push Not at hle
  have c1 := Real.neg_one_le_cos (2 * Real.pi * x.1)
  have c2 := Real.neg_one_le_cos (2 * Real.pi * x.2)
  have hc1 : Real.cos (2 * Real.pi * x.1) = -1 := by unfold psi at hle; linarith
  have hc2 : Real.cos (2 * Real.pi * x.2) = -1 := by unfold psi at hle; linarith
  have key : ∀ t : ℝ, 0 < t → t < 1 → Real.cos (2 * Real.pi * t) = -1 → t = 1 / 2 := by
    intro t ht0 ht1 hc
    have hp := Real.pi_pos
    have h1 : Real.cos (2 * Real.pi * t - Real.pi) = 1 := by
      rw [Real.cos_sub_pi, hc]
      norm_num
    have h2 : 2 * Real.pi * t - Real.pi = 0 := by
      apply (Real.cos_eq_one_iff_of_lt_of_lt _ _).1 h1
      · nlinarith
      · nlinarith
    have : Real.pi * (2 * t) = Real.pi * 1 := by linarith
    have := mul_left_cancel₀ hp.ne' this
    linarith
  apply hne
  obtain ⟨h1, h2⟩ := hx
  have e1 := key x.1 h1.1 h1.2 hc1
  have e2 := key x.2 h2.1 h2.2 hc2
  exact Prod.ext e1 e2


lemma no_rep (Dt : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)) (Ψ : (ℝ × ℝ → ℝ) → ℝ)
    (hDt : ∀ f, SP f → SP (Dt f)) (hΨ0 : Ψ 0 = 0)
    (h : ∀ a b, SP a → SP b → D0 a b = Ψ (b * Dt a)) : False := by
  have hp := Real.pi_pos
  set E1 := Dt a1 with hE1
  set E2 := Dt a2 with hE2
  have sE1 : SP E1 := hDt a1 sp_a1
  have sE2 : SP E2 := hDt a2 sp_a2
  have half : 2 * Real.pi * (pt.1) = Real.pi := by simp [pt]; ring
  -- first identity
  have i1 : ∀ b, SP b → Ψ (b * E1) = b pt * (2 * Real.pi * Real.cos Real.pi) := by
    intro b hb
    rw [← h a1 b sp_a1 hb]
    unfold D0
    simp only [fd_a1]
    simp [half]
  have i2 : ∀ b, SP b → Ψ (b * E2) = ∫ x in S, b x * w2 x := by
    intro b hb
    rw [← h a2 b sp_a2 hb]
    unfold D0
    simp only [fd_a2]
    simp [w2]
  have cross : ∀ b, SP b →
      (b pt * E2 pt) * (2 * Real.pi * Real.cos Real.pi) = ∫ x in S, (b x * E1 x) * w2 x := by
    intro b hb
    have a := i1 (b * E2) (sp_mul hb sE2)
    have c := i2 (b * E1) (sp_mul hb sE1)
    have e : (b * E2) * E1 = (b * E1) * E2 := by
      funext x
      simp only [Pi.mul_apply]
      ring
    rw [e, c] at a
    simp only [Pi.mul_apply] at a
    exact a.symm
  -- g = E1 * w2
  set g : ℝ × ℝ → ℝ := E1 * w2 with hg
  have sg : SP g := sp_mul sE1 sp_w2
  have hb0 : SP (psi * g) := sp_mul sp_psi sg
  have hpsi_pt : psi pt = 0 := by
    simp only [psi, pt]
    have : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [this, Real.cos_pi]
    norm_num
  have hI : ∫ x in S, psi x * (g x * g x) = 0 := by
    have := cross (psi * g) hb0
    simp only [Pi.mul_apply, hpsi_pt, zero_mul] at this
    refine Eq.trans ?_ this.symm
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hg, Pi.mul_apply]
    ring
  have hcont : Continuous fun x => psi x * (g x * g x) :=
    sp_psi.continuous.mul (sg.continuous.mul sg.continuous)
  have hpsi_nn : ∀ x, 0 ≤ psi x * (g x * g x) := by
    intro x
    have : 0 ≤ psi x := by
      unfold psi
      have c1 := Real.neg_one_le_cos (2 * Real.pi * x.1)
      have c2 := Real.neg_one_le_cos (2 * Real.pi * x.2)
      linarith
    exact mul_nonneg this (mul_self_nonneg _)
  have hz := zero_of_integral_zero hcont hpsi_nn hI
  have gz : ∀ x ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, g x = 0 := by
    intro x hx
    by_cases hxp : x = pt
    · by_contra hne
      have hopen : IsOpen {y : ℝ × ℝ | g y ≠ 0 ∧ y ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1} :=
        (isOpen_ne_fun sg.continuous continuous_const).inter (isOpen_Ioo.prod isOpen_Ioo)
      have hmem : x ∈ {y : ℝ × ℝ | g y ≠ 0 ∧ y ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1} := ⟨hne, hx⟩
      have hev : ∀ᶠ y in nhdsWithin x {x}ᶜ, g y ≠ 0 ∧ y ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 :=
        eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds hmem)
      obtain ⟨y, ⟨hy1, hy2⟩, hyne⟩ := (hev.and self_mem_nhdsWithin).exists
      have hyne' : y ≠ pt := by
        rw [← hxp]
        exact hyne
      have := hz y hy2
      have hpos := psi_pos hy2 hyne'
      have : g y * g y = 0 := by
        rcases mul_eq_zero.1 this with h0 | h0
        · exact absurd h0 hpos.ne'
        · exact h0
      exact hy1 (mul_self_eq_zero.1 this)
    · have := hz x hx
      have hpos := psi_pos hx hxp
      have : g x * g x = 0 := by
        rcases mul_eq_zero.1 this with h0 | h0
        · exact absurd h0 hpos.ne'
        · exact h0
      exact mul_self_eq_zero.1 this
  -- the final test function
  have hb1 : SP (cc * w2) := sp_mul sp_cc sp_w2
  have hzero : (cc * w2) * E1 = 0 := by
    funext x
    have e : ((cc * w2) * E1) x = cc x * g x := by
      simp only [hg, Pi.mul_apply]
      ring
    rw [e]
    have e2 : cc x * g x = cc (Int.fract x.1, Int.fract x.2) * g (Int.fract x.1, Int.fract x.2) := by
      rw [per_fract sp_cc x, per_fract sg x]
    rw [e2]
    by_cases hy : (Int.fract x.1, Int.fract x.2) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
    · rw [gz _ hy]
      simp
    · have : Int.fract x.1 = 0 ∨ Int.fract x.2 = 0 := by
        by_contra hcon
        push Not at hcon
        exact hy ⟨⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hcon.1), Int.fract_lt_one _⟩,
          ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hcon.2), Int.fract_lt_one _⟩⟩
      rcases this with h0 | h0
      · simp [cc, h0]
      · simp [cc, h0]
  have hfin := i1 (cc * w2) hb1
  rw [hzero, hΨ0] at hfin
  have hccpt : cc pt = 4 := by
    simp only [cc, pt]
    have : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [this, Real.cos_pi]
    norm_num
  have hwpt : w2 pt = -(2 * Real.pi) := by
    simp only [w2, pt]
    have : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [this, Real.cos_pi]
    ring
  simp only [Pi.mul_apply, hccpt, hwpt, Real.cos_pi] at hfin
  nlinarith [mul_pos hp hp]

end Aux80189

theorem OMA.solution : type_of% @OMA.S_mo_80189.main := by
  intro H
  obtain ⟨Dt, Ψ, hDt, -, -, -, -, -, hΨsm, -, hrep⟩ := H Aux80189.D0
    ⟨fun f f' g hf hf' hg => Aux80189.D0_add_left hf hf' hg,
     fun c f g hf _ => Aux80189.D0_smul_left c hf,
     fun f g g' hf hg hg' => Aux80189.D0_add_right hf hg hg',
     fun c f g _ _ => Aux80189.D0_smul_right c⟩
    ⟨1, 1 + MeasureTheory.volume.real Aux80189.S,
      fun f g _ _ M N hM hN => Aux80189.D0_bound hM hN⟩
    (fun f g h hf hg hh => Aux80189.D0_leibniz hf hg hh)
  have h0 : Ψ 0 = 0 := by
    have := hΨsm 0 Aux80189.a1 Aux80189.sp_a1
    simpa using this
  exact Aux80189.no_rep Dt Ψ hDt h0 hrep
