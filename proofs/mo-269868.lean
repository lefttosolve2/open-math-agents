import OMAStatements.S_mo_269868

namespace OMA.P_mo_269868

open OMA.S_mo_269868 MeasureTheory SchwartzMap
open scoped FourierTransform ContDiff BigOperators

noncomputable def e1 : Plane := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

lemma e1_ne_zero : e1 ≠ 0 := by
  intro h
  have h0 : e1 0 = (0 : Plane) 0 := congr_fun (congr_arg WithLp.ofLp h) 0
  simp [e1] at h0

lemma norm_e1 : ‖e1‖ = 1 := by
  simp [e1]

lemma inner_e1_e1 : inner ℝ e1 e1 = 1 := by
  simp [e1]

/-- The `m₁`-subalgebra of Schwartz functions taking the same value at `0` and `e₁`. -/
def A0 : Set SPlane := {h : SPlane | h 0 = h e1}

lemma isM1Subalgebra_A0 : IsM1Subalgebra A0 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro f hf g hg
    change f 0 + g 0 = f e1 + g e1
    rw [hf, hg]
  · intro c f hf
    change c * f 0 = c * f e1
    rw [hf]
  · intro f hf g hg
    change m1 f g 0 = m1 f g e1
    simp only [m1, SchwartzMap.pairing_apply, ContinuousLinearMap.mul_apply']
    rw [hf, hg]

lemma not_separatesCompacts_A0 : ¬ SeparatesCompacts A0 := by
  intro hsep
  let K : Fin 2 → Set Plane := fun i => if i = 0 then {0} else {e1}
  have hcomp : ∀ i, IsCompact (K i) := by
    intro i; fin_cases i <;> simp [K]
  have hdisj : Pairwise (fun i j => Disjoint (K i) (K j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change Disjoint ({0} : Set Plane) {e1}
      exact Set.disjoint_singleton.mpr e1_ne_zero.symm
    · change Disjoint ({e1} : Set Plane) {0}
      exact Set.disjoint_singleton.mpr e1_ne_zero
    · exact (hij rfl).elim
  obtain ⟨f, hfA, hfdisj⟩ := hsep 2 K hcomp hdisj
  have h01 : Disjoint (f '' K 0) (f '' K 1) := hfdisj (by decide)
  have hmem0 : f 0 ∈ f '' K 0 := ⟨0, by simp [K], rfl⟩
  have hmem1 : f 0 ∈ f '' K 1 := ⟨e1, by simp [K], hfA.symm⟩
  exact Set.disjoint_left.mp h01 hmem0 hmem1

lemma hasCompactSupport_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → Plane → ℝ)
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (HasCompactSupport.zero : HasCompactSupport (0 : Plane → ℝ))
  | @insert a s ha ih =>
    have h1 : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Construct a real-valued `C^∞` compactly supported function that is `≥ 1` on `K`
and `= 0` on a closed set `F` disjoint from `K`, with explicit upper bound. -/
lemma exists_smooth_bump_sep {K F : Set Plane} (hK : IsCompact K) (hF : IsClosed F)
    (hdisj : Disjoint K F) :
    ∃ (g : Plane → ℝ) (B : ℝ),
      0 ≤ B ∧ ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ B) ∧
      (∀ x ∈ K, 1 ≤ g x) ∧
      (∀ x ∈ F, g x = 0) := by
  have hopen : IsOpen Fᶜ := hF.isOpen_compl
  have hrad : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ Fᶜ := by
    intro x hx
    have hxU : x ∈ Fᶜ := Set.disjoint_left.mp hdisj hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hxU
    exact ⟨r / 2, by positivity, Set.Subset.trans (Metric.closedBall_subset_ball (by linarith)) hball⟩
  choose r hr_pos hr_sub using hrad
  classical
  let U : Plane → Set Plane := fun x =>
    if hx : x ∈ K then Metric.ball x (r x hx / 2) else ∅
  have hUopen : ∀ x, IsOpen (U x) := by
    intro x; by_cases hx : x ∈ K <;> simp [U, hx, Metric.isOpen_ball]
  have hcov : K ⊆ ⋃ x, U x := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    simp only [U, hx, ↓reduceDIte, Metric.mem_ball, dist_self]
    linarith [hr_pos x hx]
  obtain ⟨S, hScov⟩ := hK.elim_finite_subcover U hUopen hcov
  let S' : Finset Plane := S.filter (fun x => x ∈ K)
  let bumpAt : Plane → Plane → ℝ := fun x y =>
    if hx : x ∈ K then
      (⟨r x hx / 2, r x hx, by linarith [hr_pos x hx], by linarith [hr_pos x hx]⟩ : ContDiffBump x) y
    else 0
  let g : Plane → ℝ := fun y => ∑ x ∈ S', bumpAt x y
  refine ⟨g, (S'.card : ℝ), by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · refine ContDiff.sum fun x _ => ?_
    by_cases hx : x ∈ K
    · simp only [bumpAt, hx, ↓reduceDIte]
      exact ContDiffBump.contDiff _
    · simp only [bumpAt, hx, ↓reduceDIte]
      exact contDiff_const
  · refine hasCompactSupport_finset_sum_fun S' bumpAt fun x _ => ?_
    by_cases hx : x ∈ K
    · simp only [bumpAt, hx, ↓reduceDIte]
      exact ContDiffBump.hasCompactSupport _
    · simp only [bumpAt, hx, ↓reduceDIte]
      exact HasCompactSupport.zero
  · intro y
    constructor
    · refine Finset.sum_nonneg fun x _ => ?_
      by_cases hx : x ∈ K
      · simp only [bumpAt, hx, ↓reduceDIte]; exact ContDiffBump.nonneg' _ y
      · simp [bumpAt, hx]
    · calc
        ∑ x ∈ S', bumpAt x y ≤ ∑ _x ∈ S', (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : x ∈ K
          · simp only [bumpAt, hx, ↓reduceDIte]
            exact (⟨r x hx / 2, r x hx, by linarith [hr_pos x hx], by linarith [hr_pos x hx]⟩ : ContDiffBump x).le_one
          · simp [bumpAt, hx]
        _ = (S'.card : ℝ) := by simp
  · intro y hy
    have hyU : y ∈ ⋃ x ∈ S, U x := hScov hy
    obtain ⟨x, hxS, hyUx⟩ := Set.mem_iUnion₂.mp hyU
    have hxK : x ∈ K := by
      by_contra hnot
      simp [U, hnot] at hyUx
    have hxS' : x ∈ S' := Finset.mem_filter.mpr ⟨hxS, hxK⟩
    have hyball : y ∈ Metric.closedBall x (r x hxK / 2) := by
      simp only [U, hxK, ↓reduceDIte] at hyUx
      exact Metric.ball_subset_closedBall hyUx
    have hval : bumpAt x y = 1 := by
      simp only [bumpAt, hxK, ↓reduceDIte]
      exact ContDiffBump.one_of_mem_closedBall _ hyball
    calc
      (1 : ℝ) = bumpAt x y := hval.symm
      _ ≤ ∑ z ∈ S', bumpAt z y := by
        refine Finset.single_le_sum (f := fun z => bumpAt z y) (fun z _ => ?_) hxS'
        by_cases hz : z ∈ K
        · simp only [bumpAt, hz, ↓reduceDIte]; exact ContDiffBump.nonneg' _ y
        · simp [bumpAt, hz]
  · intro y hyF
    refine Finset.sum_eq_zero fun x hxS' => ?_
    have hxK : x ∈ K := (Finset.mem_filter.mp hxS').2
    simp only [bumpAt, hxK, ↓reduceDIte]
    have hnotmem : y ∉ Metric.ball x (r x hxK) := by
      intro hmem
      exact (hr_sub x hxK (Metric.ball_subset_closedBall hmem)) hyF
    exact ContDiffBump.zero_of_le_dist _ (by simpa [Metric.mem_ball, not_lt] using hnotmem)

/-- Build a Schwartz separator for any finite pairwise disjoint family of compact sets. -/
lemma exists_schwartz_sep {n : ℕ} (K : Fin n → Set Plane)
    (hK : ∀ i, IsCompact (K i)) (hdisj : Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ f : SPlane, Pairwise (fun i j => Disjoint (f '' K i) (f '' K j)) := by
  have hex : ∀ i : Fin n, ∃ (g : Plane → ℝ) (B : ℝ),
      0 ≤ B ∧ ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ B) ∧
      (∀ x ∈ K i, 1 ≤ g x) ∧
      (∀ j : Fin n, j ≠ i → ∀ x ∈ K j, g x = 0) := by
    intro i
    let F : Set Plane := ⋃ j ∈ (Finset.univ.erase i), K j
    have hF : IsClosed F := isClosed_biUnion_finset fun j _ => (hK j).isClosed
    have hKF : Disjoint (K i) F := by
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      exact hdisj (Finset.ne_of_mem_erase hj).symm
    obtain ⟨g, B, hB0, hcd, hcs, hbd, hge1, hzero⟩ := exists_smooth_bump_sep (hK i) hF hKF
    refine ⟨g, B, hB0, hcd, hcs, hbd, hge1, fun j hji x hx => ?_⟩
    exact hzero x (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hx⟩)
  choose g B hB0 hcd hcs hbd hge1 hzero using hex
  let M : ℝ := (∑ i : Fin n, B i) + 2
  have hM1 : 1 < M := by
    have hnn : 0 ≤ ∑ i : Fin n, B i := Finset.sum_nonneg fun i _ => hB0 i
    linarith
  have hB_lt_M : ∀ i : Fin n, B i < M := by
    intro i
    have hle : B i ≤ ∑ j : Fin n, B j := Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_univ i)
    linarith
  let fFun : Plane → ℂ := fun y =>
    ((∑ i : Fin n, M ^ i.val * g i y : ℝ) : ℂ)
  have hf_cs : HasCompactSupport fFun := by
    have hreal : HasCompactSupport (fun y => ∑ i : Fin n, M ^ i.val * g i y) :=
      hasCompactSupport_finset_sum_fun Finset.univ (fun i y => M ^ i.val * g i y)
        fun i _ => (hcs i).mul_left
    exact hreal.comp_left Complex.ofReal_zero
  have hf_cd : ContDiff ℝ ∞ fFun := by
    have hreal : ContDiff ℝ ∞ (fun y => ∑ i ∈ (Finset.univ : Finset (Fin n)), M ^ i.val * g i y) :=
      ContDiff.sum fun i _ => contDiff_const.mul (hcd i)
    exact Complex.ofRealCLM.contDiff.comp hreal
  let f : SPlane := hf_cs.toSchwartzMap hf_cd
  refine ⟨f, fun i j hij => ?_⟩
  dsimp only
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  have hre : (f y).re = (f x).re := congr_arg Complex.re heq
  have hfx : (f x).re = M ^ i.val * g i x := by
    change (∑ k : Fin n, M ^ k.val * g k x) = M ^ i.val * g i x
    rw [Finset.sum_eq_single i]
    · intro k _ hki
      rw [hzero k i hki.symm x hx, mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hfy : (f y).re = M ^ j.val * g j y := by
    change (∑ k : Fin n, M ^ k.val * g k y) = M ^ j.val * g j y
    rw [Finset.sum_eq_single j]
    · intro k _ hkj
      rw [hzero k j hkj.symm y hy, mul_zero]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rw [hfx, hfy] at hre
  have hMpos : 0 < M := by linarith
  have hi_lo : M ^ i.val ≤ M ^ i.val * g i x := by
    nlinarith [pow_pos hMpos i.val, hge1 i x hx]
  have hi_hi : M ^ i.val * g i x < M ^ (i.val + 1) := by
    rw [pow_succ]
    exact mul_lt_mul_of_pos_left (lt_of_le_of_lt (hbd i x).2 (hB_lt_M i)) (pow_pos hMpos i.val)
  have hj_lo : M ^ j.val ≤ M ^ j.val * g j y := by
    nlinarith [pow_pos hMpos j.val, hge1 j y hy]
  have hj_hi : M ^ j.val * g j y < M ^ (j.val + 1) := by
    rw [pow_succ]
    exact mul_lt_mul_of_pos_left (lt_of_le_of_lt (hbd j y).2 (hB_lt_M j)) (pow_pos hMpos j.val)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hpow : M ^ (i.val + 1) ≤ M ^ j.val :=
      pow_le_pow_right₀ (le_of_lt hM1) hlt
    linarith
  · have hpow : M ^ (j.val + 1) ≤ M ^ i.val :=
      pow_le_pow_right₀ (le_of_lt hM1) hgt
    linarith

/-- Linear functional `L g = (𝓕⁻ g) 0 - (𝓕⁻ g) e₁`. -/
noncomputable def L (g : SPlane) : ℂ := (𝓕⁻ g) 0 - (𝓕⁻ g) e1

lemma L_sub_smul (f ψ : SPlane) (c : ℂ) : L (f - c • ψ) = L f - c * L ψ := by
  unfold L
  have hsub : 𝓕⁻ (f - c • ψ) = 𝓕⁻ f - c • 𝓕⁻ ψ := by
    change FourierTransform.fourierInvCLM ℂ SPlane (f - c • ψ) =
      FourierTransform.fourierInvCLM ℂ SPlane f - c • FourierTransform.fourierInvCLM ℂ SPlane ψ
    rw [map_sub, map_smul]
  rw [hsub]
  simp only [sub_apply, smul_apply, smul_eq_mul]
  ring

lemma fourierInv_apply_eq_integral (g : SPlane) (w : Plane) :
    (𝓕⁻ g) w = ∫ x : Plane, (Real.fourierChar (inner ℝ x w) : ℂ) * g x := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  rfl

lemma cos_le_zero_of_mem_quarter_three_quarter {R : ℕ} {t : ℝ}
    (ht1 : (R : ℝ) + 1 / 4 ≤ t) (ht2 : t ≤ (R : ℝ) + 3 / 4) :
    Real.cos (2 * Real.pi * t) ≤ 0 := by
  have heq : 2 * Real.pi * t = 2 * Real.pi * (t - (R : ℝ)) + (R : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [heq, Real.cos_add_int_mul_two_pi]
  have hpi := Real.pi_pos
  have h1 : Real.pi / 2 ≤ 2 * Real.pi * (t - (R : ℝ)) := by nlinarith
  have h2 : 2 * Real.pi * (t - (R : ℝ)) ≤ 3 * Real.pi / 2 := by nlinarith
  exact Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)

lemma exists_psi_L_ne_zero (R : ℕ) :
    ∃ ψ : SPlane, L ψ ≠ 0 ∧ ∀ x : Plane, ‖x‖ < (R : ℝ) → ψ x = 0 := by
  let p : Plane := ((R : ℝ) + 1 / 2) • e1
  let b : ContDiffBump p := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hcs : HasCompactSupport (fun x : Plane => (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hcd : ContDiff ℝ ∞ (fun x : Plane => (b x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let ψ : SPlane := hcs.toSchwartzMap hcd
  refine ⟨ψ, ?_, ?_⟩
  · intro hL0
    have hLre : (L ψ).re = 0 := by rw [hL0]; simp
    have h1 : (𝓕⁻ ψ) 0 = ∫ x : Plane, ψ x := by
      rw [fourierInv_apply_eq_integral]
      simp
    have h2 : (𝓕⁻ ψ) e1 = ∫ x : Plane, (Real.fourierChar (inner ℝ x e1) : ℂ) * ψ x :=
      fourierInv_apply_eq_integral ψ e1
    have hint1 : Integrable (fun x : Plane => ψ x) := ψ.integrable
    have hint2 : Integrable (fun x : Plane => (Real.fourierChar (inner ℝ x e1) : ℂ) * ψ x) := by
      refine hint1.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact ((continuous_subtype_val.comp
          (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))).aestronglyMeasurable.mul
          ψ.continuous.aestronglyMeasurable)
      · rw [norm_mul, Circle.norm_coe, one_mul]
    have hLeq : L ψ = ∫ x : Plane, (1 - (Real.fourierChar (inner ℝ x e1) : ℂ)) * ψ x := by
      unfold L
      rw [h1, h2, ← integral_sub hint1 hint2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      ring
    have hraw : Integrable (fun x : Plane => (1 - (Real.fourierChar (inner ℝ x e1) : ℂ)) * ψ x) := by
      refine (hint1.sub hint2).congr (Filter.Eventually.of_forall fun x => ?_)
      change ψ x - (Real.fourierChar (inner ℝ x e1) : ℂ) * ψ x = _
      ring
    have hpoint : ∀ x : Plane,
        Complex.reCLM ((1 - (Real.fourierChar (inner ℝ x e1) : ℂ)) * ψ x) =
          (1 - Real.cos (2 * Real.pi * inner ℝ x e1)) * b x := by
      intro x
      change ((1 - (Real.fourierChar (inner ℝ x e1) : ℂ)) * (b x : ℂ)).re = _
      rw [Real.fourierChar_apply]
      simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      rw [Complex.exp_ofReal_mul_I_re]
    have hReInt : (L ψ).re =
        ∫ x : Plane, (1 - Real.cos (2 * Real.pi * inner ℝ x e1)) * b x := by
      rw [hLeq, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hraw]
      exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
    have hfn_int : Integrable (fun x : Plane => (1 - Real.cos (2 * Real.pi * inner ℝ x e1)) * b x) :=
      (Complex.reCLM.integrable_comp hraw).congr (Filter.Eventually.of_forall hpoint)
    have hnn : ∀ x : Plane, 0 ≤ (1 - Real.cos (2 * Real.pi * inner ℝ x e1)) * b x := by
      intro x
      exact mul_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * inner ℝ x e1)]) (b.nonneg' x)
    have hball_ge : ∀ x ∈ Metric.ball p (1 / 8),
        (1 : ℝ) ≤ (1 - Real.cos (2 * Real.pi * inner ℝ x e1)) * b x := by
      intro x hx
      have hbx : b x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      rw [hbx, mul_one]
      have hdist : ‖x - p‖ ≤ 1 / 4 := by
        have hlt : dist x p < 1 / 8 := Metric.mem_ball.mp hx
        rw [dist_eq_norm] at hlt
        linarith
      have hinner_diff : |inner ℝ x e1 - ((R : ℝ) + 1 / 2)| ≤ 1 / 4 := by
        have hp_in : inner ℝ p e1 = (R : ℝ) + 1 / 2 := by
          simp [p, real_inner_smul_left, norm_e1]
        rw [← hp_in, ← inner_sub_left]
        calc
          |inner ℝ (x - p) e1| ≤ ‖x - p‖ * ‖e1‖ := abs_real_inner_le_norm (x - p) e1
          _ = ‖x - p‖ := by rw [norm_e1, mul_one]
          _ ≤ 1 / 4 := hdist
      rw [abs_le] at hinner_diff
      have hcos := cos_le_zero_of_mem_quarter_three_quarter (R := R) (t := inner ℝ x e1)
        (by linarith) (by linarith)
      linarith
    have hmeas : MeasurableSet (Metric.ball p (1 / 8)) := Metric.isOpen_ball.measurableSet
    have hset_le : ∫ x in Metric.ball p (1 / 8), (1 : ℝ) ≤
        ∫ x in Metric.ball p (1 / 8), (1 - Real.cos (2 * Real.pi * inner ℝ x e1)) * b x := by
      refine setIntegral_mono_on ?_ hfn_int.integrableOn hmeas hball_ge
      exact integrableOn_const (hs := measure_ball_lt_top.ne)
    have htot_le : ∫ x in Metric.ball p (1 / 8), (1 - Real.cos (2 * Real.pi * inner ℝ x e1)) * b x ≤
        ∫ x : Plane, (1 - Real.cos (2 * Real.pi * inner ℝ x e1)) * b x :=
      setIntegral_le_integral hfn_int (Filter.Eventually.of_forall hnn)
    have hvol_pos : (0 : ℝ) < ∫ _x in Metric.ball p (1 / 8), (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume p (by norm_num)).ne'
        measure_ball_lt_top.ne
    linarith
  · intro x hx
    change (b x : ℂ) = 0
    have hnorm_p : ‖p‖ = (R : ℝ) + 1 / 2 := by
      simp [p, norm_smul, norm_e1]
      positivity
    have hdist : 1 / 4 ≤ dist x p := by
      rw [dist_eq_norm]
      have htri : ‖p‖ - ‖x‖ ≤ ‖p - x‖ := norm_sub_norm_le p x
      rw [norm_sub_rev] at htri
      linarith
    rw [b.zero_of_le_dist hdist, Complex.ofReal_zero]

lemma separatesCompacts_fourier_A0 :
    SeparatesCompacts ((𝓕 : SPlane → SPlane) '' A0) := by
  intro n K hK hdisj
  obtain ⟨f, hfsep⟩ := exists_schwartz_sep K hK hdisj
  have hcomp_all : IsCompact (⋃ i : Fin n, K i) := isCompact_iUnion hK
  obtain ⟨R0, hR0⟩ := hcomp_all.isBounded.subset_ball (0 : Plane)
  obtain ⟨R, hR⟩ := exists_nat_gt (max R0 0)
  obtain ⟨ψ, hLψ, hψ0⟩ := exists_psi_L_ne_zero R
  let g : SPlane := f - (L f / L ψ) • ψ
  have hg_mem : g ∈ (𝓕 : SPlane → SPlane) '' A0 := by
    refine ⟨𝓕⁻ g, ?_, FourierInvPair.fourier_fourierInv_eq g⟩
    change (𝓕⁻ g) 0 = (𝓕⁻ g) e1
    have hLg : L g = 0 := by
      dsimp [g]
      rw [L_sub_smul, div_mul_cancel₀ _ hLψ, sub_self]
    exact sub_eq_zero.mp hLg
  refine ⟨g, hg_mem, fun i j hij => ?_⟩
  have hEq : ∀ k : Fin n, g '' K k = f '' K k := by
    intro k
    refine Set.image_congr fun x hx => ?_
    have hxball : x ∈ Metric.ball (0 : Plane) R0 := hR0 (Set.mem_iUnion.mpr ⟨k, hx⟩)
    have hxnorm : ‖x‖ < (R : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right] at hxball
      linarith [le_max_left R0 0]
    dsimp [g]
    rw [sub_apply, smul_apply, smul_eq_mul, hψ0 x hxnorm, mul_zero, sub_zero]
  dsimp only
  rw [hEq i, hEq j]
  exact hfsep hij

end OMA.P_mo_269868

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269868.main) := by
  rintro ⟨h1, _⟩
  have hiff := h1 OMA.P_mo_269868.A0 OMA.P_mo_269868.isM1Subalgebra_A0
  exact OMA.P_mo_269868.not_separatesCompacts_A0 (hiff.mpr OMA.P_mo_269868.separatesCompacts_fourier_A0)
