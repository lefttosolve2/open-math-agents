import OMAStatements.S_mo_383369

/-! Variational (energy-minimization) proof, following the alternative in
Guy Fsone's answer https://mathoverflow.net/a/383833 (CC BY-SA 4.0). -/

namespace OMA.S_mo_383369.Aux
open MeasureTheory

lemma key (g : ℝ → ℝ) (hg : Continuous g) (hm : Monotone g) (s h : ℝ) :
    g s * h ≤ (∫ t in (0:ℝ)..(s+h), g t) - (∫ t in (0:ℝ)..s, g t) ∧
    (∫ t in (0:ℝ)..(s+h), g t) - (∫ t in (0:ℝ)..s, g t) ≤ g (s + h) * h := by
  rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)]
  rcases le_or_gt 0 h with hh | hh
  · have h1 : ∫ t in s..(s+h), g s ≤ ∫ t in s..(s+h), g t :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hg.intervalIntegrable _ _) (fun x hx => hm hx.1)
    have h2 : ∫ t in s..(s+h), g t ≤ ∫ t in s..(s+h), g (s+h) :=
      intervalIntegral.integral_mono_on (by linarith) (hg.intervalIntegrable _ _)
        intervalIntegrable_const (fun x hx => hm hx.2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
    constructor <;> nlinarith
  · rw [intervalIntegral.integral_symm]
    have h1 : ∫ t in (s+h)..s, g (s+h) ≤ ∫ t in (s+h)..s, g t :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hg.intervalIntegrable _ _) (fun x hx => hm hx.1)
    have h2 : ∫ t in (s+h)..s, g t ≤ ∫ t in (s+h)..s, g s :=
      intervalIntegral.integral_mono_on (by linarith) (hg.intervalIntegrable _ _)
        intervalIntegrable_const (fun x hx => hm hx.2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
    constructor <;> nlinarith

lemma bdd_of_cont (F : ℝ → ℝ) (hF : Continuous F) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ y, |y| ≤ M → |F y| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  have := hC y (abs_le.mp hy)
  rw [Real.norm_eq_abs] at this
  exact le_trans this (le_max_left _ _)

lemma integ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall h)

lemma exp_bound {X : Type} {k : ℕ} (φ : Fin k → X → ℝ) (B : ℝ) (hB : ∀ i x, ‖φ i x‖ ≤ B)
    (c : Fin k → ℝ) (x : X) : |expansion φ c x| ≤ ∑ j, |c j| * B := by
  unfold expansion
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hB j x) (abs_nonneg _)

lemma exp_meas {X : Type} [MeasurableSpace X] {k : ℕ} (φ : Fin k → X → ℝ)
    (hφ : ∀ i, Measurable (φ i)) (c : Fin k → ℝ) : Measurable (expansion φ c) := by
  unfold expansion
  exact Finset.measurable_sum _ fun j _ => (hφ j).const_mul _

lemma exp_single {X : Type} {k : ℕ} (φ : Fin k → X → ℝ) (c : Fin k → ℝ) (i : Fin k) (t : ℝ)
    (x : X) : expansion φ (c + Pi.single i t) x = expansion φ c x + t * φ i x := by
  unfold expansion
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma qdiff {k : ℕ} (ev b c : Fin k → ℝ) (i : Fin k) (t : ℝ) :
    ∑ j, (ev j / 2 * (c + Pi.single i t : Fin k → ℝ) j ^ 2 - b j * (c + Pi.single i t : Fin k → ℝ) j) =
      ∑ j, (ev j / 2 * c j ^ 2 - b j * c j) + (ev i * c i * t + ev i / 2 * t ^ 2 - b i * t) := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp only [Pi.add_apply, Pi.single_eq_same]; ring
  · intro j _ hj
    rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero, sub_self]
  · simp

end OMA.S_mo_383369.Aux

open OMA.S_mo_383369 OMA.S_mo_383369.Aux MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_383369.main := by
  intro X _ μ _ k φ ev b ζ hφm hBex hev hζc hζ0 hζ00 hmono _ _
  obtain ⟨B, hB0, hB⟩ := hBex
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ t, g t = ζ t * t := ⟨_, fun _ => rfl⟩
  have hgfun : g = fun t => ζ t * t := funext hg
  have hgc : Continuous g := by rw [hgfun]; exact hζc.mul continuous_id
  have hgm : Monotone g := by rw [hgfun]; exact hmono
  have hg0 : g 0 = 0 := by rw [hg]; simp
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, ∀ s, G s = ∫ t in (0:ℝ)..s, g t := ⟨_, fun _ => rfl⟩
  have hGfun : G = fun s => ∫ t in (0:ℝ)..s, g t := funext hG
  have hGc : Continuous G := by
    rw [hGfun]; exact intervalIntegral.continuous_primitive (fun a b => hgc.intervalIntegrable a b) 0
  have hkey : ∀ s h, g s * h ≤ G (s + h) - G s ∧ G (s + h) - G s ≤ g (s + h) * h := by
    intro s h; rw [hG, hG]; exact key g hgc hgm s h
  have hGz : G 0 = 0 := by rw [hG]; simp
  have hGnn : ∀ s, 0 ≤ G s := by
    intro s; have := (hkey 0 s).1; rw [hg0, zero_add, hGz] at this; linarith
  -- integrability helpers
  have hint : ∀ (c' : Fin k → ℝ) (F : ℝ → ℝ), Continuous F → ∀ (w : X → ℝ), Measurable w →
      (∀ x, |w x| ≤ B ∨ w x = 1) → Integrable (fun x => F (expansion φ c' x) * w x) μ := by
    intro c' F hF w hw hwb
    obtain ⟨C, hC0, hC⟩ := bdd_of_cont F hF (∑ j, |c' j| * B)
    refine integ μ _ ((hF.measurable.comp (exp_meas φ hφm c')).mul hw) (C * max B 1) (fun x => ?_)
    rw [abs_mul]
    refine mul_le_mul (hC _ (exp_bound φ B hB c' x)) ?_ (abs_nonneg _) hC0
    rcases hwb x with h | h
    · exact h.trans (le_max_left _ _)
    · rw [h]; simp
  have hintG : ∀ c', Integrable (fun x => G (expansion φ c' x)) μ := by
    intro c'
    simpa using hint c' G hGc (fun _ => 1) measurable_const (fun _ => Or.inr rfl)
  have hintg : ∀ c' i, Integrable (fun x => g (expansion φ c' x) * φ i x) μ := by
    intro c' i
    exact hint c' g hgc (φ i) (hφm i) (fun x => Or.inl (by simpa [Real.norm_eq_abs] using hB i x))
  obtain ⟨J, hJ⟩ : ∃ J : (Fin k → ℝ) → ℝ, ∀ c, J c =
      (∑ j, (ev j / 2 * c j ^ 2 - b j * c j)) + ∫ x, G (expansion φ c x) ∂μ := ⟨_, fun _ => rfl⟩
  have hJ0 : J 0 = 0 := by
    rw [hJ]; simp [expansion, hGz]
  set S : ℝ := ∑ j, b j ^ 2 / ev j with hS
  have hT : ∀ j, 0 ≤ b j ^ 2 / ev j := fun j => div_nonneg (sq_nonneg _) (hev j).le
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hT j
  have hterm : ∀ j (x : ℝ), 0 ≤ ev j / 2 * x ^ 2 - b j * x + b j ^ 2 / ev j := by
    intro j x
    have hm : b j ^ 2 / ev j * ev j = b j ^ 2 := div_mul_cancel₀ _ (hev j).ne'
    by_contra hc
    push Not at hc
    have := mul_neg_of_pos_of_neg (hev j) hc
    nlinarith [sq_nonneg (ev j * x - b j), hev j]
  set R : ℝ := ∑ j, (2 * (|b j| + S) / ev j + 1) with hR
  have hRj : ∀ j, 2 * (|b j| + S) / ev j + 1 ≤ R := fun j =>
    Finset.single_le_sum (f := fun j => 2 * (|b j| + S) / ev j + 1)
      (fun j _ => by have := hev j; positivity) (Finset.mem_univ j)
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun j _ => by have := hev j; positivity
  have hbig : ∀ j (x : ℝ), R < |x| → S < ev j / 2 * x ^ 2 - b j * x := by
    intro j x hx
    have h1 := hRj j
    have hm : 2 * (|b j| + S) / ev j * ev j = 2 * (|b j| + S) := div_mul_cancel₀ _ (hev j).ne'
    have hev' := hev j
    have ha : ev j * |x| > 2 * (|b j| + S) + ev j := by nlinarith
    have hbx : b j * x ≤ |b j| * |x| := by rw [← abs_mul]; exact le_abs_self _
    have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have h1x : 1 ≤ |x| := by have : (0:ℝ) ≤ 2 * (|b j| + S) / ev j := by positivity
                             linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h1x) (by nlinarith : (0:ℝ) ≤ ev j * |x| / 2 - |b j|)]
  have hcoer : ∀ c, (∃ j, R < |c j|) → 0 < J c := by
    rintro c ⟨j, hj⟩
    rw [hJ]
    have h1 : ev j / 2 * c j ^ 2 - b j * c j + b j ^ 2 / ev j ≤
        ∑ i, (ev i / 2 * c i ^ 2 - b i * c i + b i ^ 2 / ev i) :=
      Finset.single_le_sum (f := fun i => ev i / 2 * c i ^ 2 - b i * c i + b i ^ 2 / ev i)
        (fun i _ => hterm i (c i)) (Finset.mem_univ j)
    rw [Finset.sum_add_distrib, ← hS] at h1
    have hTj := hT j
    have h2 := hbig j (c j) hj
    have h3 : 0 ≤ ∫ x, G (expansion φ c x) ∂μ := integral_nonneg fun x => hGnn _
    linarith
  set K : Set (Fin k → ℝ) := Set.univ.pi (fun _ => Set.Icc (-R) R) with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have h0K : (0 : Fin k → ℝ) ∈ K := by
    intro j _; simp only [Pi.zero_apply, Set.mem_Icc]; constructor <;> linarith
  obtain ⟨CK, hCK0, hCK⟩ := bdd_of_cont G hGc (∑ j : Fin k, R * B)
  have hJc : ContinuousOn J K := by
    have : J = fun c => (∑ j, (ev j / 2 * c j ^ 2 - b j * c j)) + ∫ x, G (expansion φ c x) ∂μ :=
      funext hJ
    rw [this]
    refine ContinuousOn.add (Continuous.continuousOn (by fun_prop)) ?_
    refine continuousOn_of_dominated (bound := fun _ => CK)
      (fun c _ => (hGc.measurable.comp (exp_meas φ hφm c)).aestronglyMeasurable)
      (fun c hc => Filter.Eventually.of_forall fun x => ?_) (integrable_const _)
      (Filter.Eventually.of_forall fun x => Continuous.continuousOn ?_)
    · rw [Real.norm_eq_abs]
      refine hCK _ ((exp_bound φ B hB c x).trans (Finset.sum_le_sum fun j _ => ?_))
      have := hc j (Set.mem_univ j)
      exact mul_le_mul_of_nonneg_right (abs_le.mpr this) hB0
    · unfold expansion; fun_prop
  obtain ⟨c, hcK, hcmin⟩ := hKc.exists_isMinOn ⟨0, h0K⟩ hJc
  have hmin : ∀ c', J c ≤ J c' := by
    intro c'
    by_cases h : c' ∈ K
    · exact hcmin h
    · have : ∃ j, R < |c' j| := by
        by_contra hn
        push Not at hn
        exact h (fun j _ => abs_le.mp (hn j))
      have := hcoer c' this
      have h00 : J c ≤ J 0 := hcmin h0K
      linarith
  refine ⟨c, fun i => ?_⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ → ℝ, ∀ t,
      I t = ∫ x, g (expansion φ c x + t * φ i x) * φ i x ∂μ := ⟨_, fun _ => rfl⟩
  have hvar : ∀ t, 0 ≤ t * (ev i * c i + ev i / 2 * t - b i + I t) := by
    intro t
    have h1 := hmin (c + Pi.single i t)
    rw [hJ, hJ] at h1
    have hq := qdiff ev b c i t
    have hgi := hintg (c + Pi.single i t) i
    simp only [exp_single] at hgi
    have hΦ : ∫ x, G (expansion φ (c + Pi.single i t) x) ∂μ - ∫ x, G (expansion φ c x) ∂μ
        ≤ t * I t := by
      rw [← integral_sub (hintG _) (hintG _), hI, ← integral_const_mul]
      refine integral_mono ((hintG _).sub (hintG _)) (hgi.const_mul t) (fun x => ?_)
      simp only [exp_single]
      have := (hkey (expansion φ c x) (t * φ i x)).2
      have e : g (expansion φ c x + t * φ i x) * (t * φ i x) =
          t * (g (expansion φ c x + t * φ i x) * φ i x) := by ring
      linarith
    rw [hq] at h1
    nlinarith
  have hIc : ContinuousAt I 0 := by
    have hfun : I = fun t => ∫ x, g (expansion φ c x + t * φ i x) * φ i x ∂μ := funext hI
    rw [hfun]
    obtain ⟨C, hC0, hC⟩ := bdd_of_cont g hgc (∑ j, |c j| * B + B)
    have : ContinuousOn (fun t => ∫ x, g (expansion φ c x + t * φ i x) * φ i x ∂μ)
        (Set.Icc (-1) 1) := by
      refine continuousOn_of_dominated (bound := fun _ => C * B) (fun t _ => ?_)
        (fun t ht => Filter.Eventually.of_forall fun x => ?_) (integrable_const _)
        (Filter.Eventually.of_forall fun x => Continuous.continuousOn (by fun_prop))
      · exact ((hgc.measurable.comp ((exp_meas φ hφm c).add ((hφm i).const_mul t))).mul
          (hφm i)).aestronglyMeasurable
      · have hφx : |φ i x| ≤ B := by simpa [Real.norm_eq_abs] using hB i x
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (hC _ ?_) hφx (abs_nonneg _) hC0
        have := exp_bound φ B hB c x
        have ht2 := abs_le.mpr ht
        have ht' : |t * φ i x| ≤ B := by
          rw [abs_mul]; nlinarith [abs_nonneg (φ i x), abs_nonneg t]
        exact (abs_add_le _ _).trans (by linarith)
    exact this.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hh : ContinuousAt (fun t => ev i * c i + ev i / 2 * t - b i + I t) 0 :=
    ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).sub
      continuousAt_const).add hIc
  have hpos : ∀ t ∈ Set.Ioi (0:ℝ), 0 ≤ ev i * c i + ev i / 2 * t - b i + I t := by
    intro t ht
    have := hvar t
    have ht' : (0:ℝ) < t := ht
    by_contra hc; push Not at hc; nlinarith
  have hneg : ∀ t ∈ Set.Iio (0:ℝ), ev i * c i + ev i / 2 * t - b i + I t ≤ 0 := by
    intro t ht
    have := hvar t
    have ht' : t < 0 := ht
    by_contra hc; push Not at hc; nlinarith
  have A := ge_of_tendsto (hh.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) hpos)
  have A' := le_of_tendsto (hh.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Iio 0) hneg)
  have hI0 : I 0 = ∫ x, ζ (expansion φ c x) * expansion φ c x * φ i x ∂μ := by
    rw [hI]; simp [hg]
  simp only [mul_zero, add_zero] at A A'
  linarith
