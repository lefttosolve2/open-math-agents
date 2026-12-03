import OMAStatements.S_mo_464387

open scoped Topology Classical
open Filter Set Metric
open OMA.S_mo_464387

namespace OMA.P_mo_464387

/-! ### Coordinate helpers and basic definitions -/

noncomputable def mk2 (u v : ℝ) : E2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u, v]

noncomputable def mk3 (x y z : ℝ) : E3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z]

noncomputable def toE3CLM : (Fin 3 → ℝ) →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] lemma mk2_0 (u v : ℝ) : mk2 u v 0 = u := rfl
@[simp] lemma mk2_1 (u v : ℝ) : mk2 u v 1 = v := rfl
@[simp] lemma mk3_0 (x y z : ℝ) : mk3 x y z 0 = x := rfl
@[simp] lemma mk3_1 (x y z : ℝ) : mk3 x y z 1 = y := rfl
@[simp] lemma mk3_2 (x y z : ℝ) : mk3 x y z 2 = z := rfl

lemma E2_ext {a b : E2} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i; fin_cases i <;> assumption

lemma E3_ext {a b : E3} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  ext i; fin_cases i <;> assumption

lemma E2_norm_sq (w : E2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma E3_norm_sq (p : E3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]

lemma E3_inner (a b : E3) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three, mul_comm, add_assoc]

lemma continuous_mk2 : Continuous (fun p : ℝ × ℝ => mk2 p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i; fin_cases i
  · exact continuous_fst
  · exact continuous_snd

noncomputable def projXY : E3 →L[ℝ] E2 :=
  { toFun := fun p => mk2 (p 0) (p 1)
    map_add' := fun p q => by apply E2_ext <;> simp
    map_smul' := fun c p => by apply E2_ext <;> simp
    cont := continuous_mk2.comp
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.prodMk
        (EuclideanSpace.proj (1 : Fin 3)).continuous) }

@[simp] lemma projXY_0 (p : E3) : projXY p 0 = p 0 := rfl
@[simp] lemma projXY_1 (p : E3) : projXY p 1 = p 1 := rfl

lemma projXY_mk3 (x y z : ℝ) : projXY (mk3 x y z) = mk2 x y := by
  apply E2_ext <;> rfl

lemma continuous_mk3 {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a => mk3 (f a) (g a) (h a)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i; fin_cases i <;> assumption

lemma continuousOn_mk3 {α : Type*} [TopologicalSpace α] {s : Set α} {f g h : α → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    ContinuousOn (fun a => mk3 (f a) (g a) (h a)) s := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn ?_
  rw [continuousOn_pi]
  intro i; fin_cases i <;> assumption

def openHP : Set E2 := {w | 0 < w 1}

lemma isOpen_openHP : IsOpen openHP :=
  isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous

lemma isClosed_halfPlane : IsClosed halfPlane :=
  isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous

lemma openHP_subset_halfPlane : openHP ⊆ halfPlane := fun w hw => show 0 ≤ w 1 from le_of_lt hw

lemma closure_openHP : closure openHP = halfPlane := by
  apply Subset.antisymm
  · exact closure_minimal openHP_subset_halfPlane isClosed_halfPlane
  · intro w hw
    have hw' : 0 ≤ w 1 := hw
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨mk2 (w 0) (w 1 + ε / 2), ?_, ?_⟩
    · change 0 < w 1 + ε / 2
      linarith
    · rw [dist_eq_norm]
      have hsq : ‖w - mk2 (w 0) (w 1 + ε / 2)‖ ^ 2 = (ε / 2) ^ 2 := by
        rw [E2_norm_sq]; simp
      have hn : ‖w - mk2 (w 0) (w 1 + ε / 2)‖ = ε / 2 := by
        nlinarith [norm_nonneg (w - mk2 (w 0) (w 1 + ε / 2))]
      linarith

/-! ### Counterexample parametrization `Phi` on `halfPlane` -/

def r2 (w : E2) : ℝ := w 0 ^ 2 + w 1 ^ 2

lemma r2_eq_norm_sq (w : E2) : r2 w = ‖w‖ ^ 2 := (E2_norm_sq w).symm

lemma r2_nonneg (w : E2) : 0 ≤ r2 w := by unfold r2; positivity

lemma r2_eq_zero_iff (w : E2) : r2 w = 0 ↔ w = 0 := by
  rw [r2_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]

lemma r2_pos_of_ne_zero {w : E2} (hw : w ≠ 0) : 0 < r2 w :=
  lt_of_le_of_ne (r2_nonneg w) (Ne.symm (mt (r2_eq_zero_iff w).mp hw))

lemma continuous_r2 : Continuous r2 := by
  unfold r2
  fun_prop

noncomputable def theta (w : E2) : ℝ :=
  if 0 < w 1 then Real.pi / 2 - Real.arctan (w 0 / w 1)
  else if 0 ≤ w 0 then 0 else Real.pi

lemma theta_nonneg (w : E2) : 0 ≤ theta w := by
  unfold theta
  split_ifs
  · linarith [Real.arctan_lt_pi_div_two (w 0 / w 1)]
  · exact le_rfl
  · exact le_of_lt Real.pi_pos

lemma theta_le_pi (w : E2) : theta w ≤ Real.pi := by
  unfold theta
  split_ifs
  · linarith [Real.neg_pi_div_two_lt_arctan (w 0 / w 1)]
  · exact le_of_lt Real.pi_pos
  · exact le_rfl

lemma theta_pos_of_openHP {w : E2} (hw : w ∈ openHP) : 0 < theta w := by
  have hv : 0 < w 1 := hw
  unfold theta
  rw [if_pos hv]
  linarith [Real.arctan_lt_pi_div_two (w 0 / w 1)]

lemma theta_lt_pi_of_openHP {w : E2} (hw : w ∈ openHP) : theta w < Real.pi := by
  have hv : 0 < w 1 := hw
  unfold theta
  rw [if_pos hv]
  linarith [Real.neg_pi_div_two_lt_arctan (w 0 / w 1)]

lemma continuousOn_theta : ContinuousOn theta (halfPlane \ {0}) := by
  intro w ⟨hw_hp, hw_ne⟩
  by_cases hv : 0 < w 1
  · have hopen : openHP ∈ 𝓝[halfPlane \ {0}] w :=
      nhdsWithin_le_nhds (isOpen_openHP.mem_nhds hv)
    have heq : theta =ᶠ[𝓝[halfPlane \ {0}] w]
        fun z => Real.pi / 2 - Real.arctan (z 0 / z 1) := by
      filter_upwards [hopen] with z hz
      unfold theta; exact if_pos hz
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ heq (by unfold theta; exact if_pos hv)
    have hcont : ContinuousAt (fun z : E2 => Real.pi / 2 - Real.arctan (z 0 / z 1)) w := by
      refine continuousAt_const.sub (Real.continuous_arctan.continuousAt.comp ?_)
      exact (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt.div
        (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousAt (ne_of_gt hv)
    exact hcont.continuousWithinAt
  · have hv0 : w 1 = 0 := le_antisymm (not_lt.mp hv) hw_hp
    have hu_ne : w 0 ≠ 0 := by
      intro h0; exact hw_ne (E2_ext h0 hv0)
    rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
    · -- w 0 < 0, w 1 = 0: theta w = pi
      have htw : theta w = Real.pi := by
        unfold theta; rw [if_neg hv, if_neg (not_le.mpr hu_neg)]
      rw [ContinuousWithinAt, htw, Metric.tendsto_nhds]
      intro ε hε
      have htan : Tendsto (fun t : ℝ => Real.pi / 2 - Real.arctan t) atBot (𝓝 Real.pi) := by
        have h1 : Tendsto (fun t : ℝ => Real.pi / 2 - Real.arctan t) atBot (𝓝 (Real.pi / 2 - -(Real.pi / 2))) :=
          tendsto_const_nhds.sub (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds)
        convert h1 using 1; ring
      rw [Metric.tendsto_nhds] at htan
      obtain ⟨M, hM⟩ := (Filter.eventually_atBot.mp (htan ε hε))
      let M' := min M (-1)
      have hM'_neg : M' < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hδ_pos : 0 < min (-w 0 / 2) ((-w 0 / 2) / (-M')) :=
        lt_min (div_pos (by linarith) two_pos) (div_pos (div_pos (by linarith) two_pos) (by linarith))
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds w hδ_pos),
        self_mem_nhdsWithin] with z hz ⟨hz_hp, _⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h0 : |z 0 - w 0| < -w 0 / 2 := by
        calc |z 0 - w 0| = ‖(z - w) 0‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖z - w‖ := PiLp.norm_apply_le (z - w) 0
          _ < min (-w 0 / 2) ((-w 0 / 2) / (-M')) := hz
          _ ≤ -w 0 / 2 := min_le_left _ _
      have hz0_lt : z 0 < w 0 / 2 := by linarith [(abs_lt.mp h0).2]
      have hz0_neg : z 0 < 0 := by linarith
      by_cases hzv : 0 < z 1
      · have h1 : z 1 < (-w 0 / 2) / (-M') := by
          calc z 1 = |z 1 - w 1| := by rw [hv0, sub_zero, abs_of_pos hzv]
            _ = ‖(z - w) 1‖ := by simp [Real.norm_eq_abs]
            _ ≤ ‖z - w‖ := PiLp.norm_apply_le (z - w) 1
            _ < min (-w 0 / 2) ((-w 0 / 2) / (-M')) := hz
            _ ≤ (-w 0 / 2) / (-M') := min_le_right _ _
        have hdiv : z 0 / z 1 ≤ M := by
          have h1' : z 1 * (-M') < -w 0 / 2 := (lt_div_iff₀ (by linarith)).mp h1
          have h2' : z 0 / z 1 ≤ M' := by
            rw [div_le_iff₀ hzv]; linarith
          exact le_trans h2' (min_le_left _ _)
        unfold theta; rw [if_pos hzv]
        exact hM (z 0 / z 1) hdiv
      · unfold theta; rw [if_neg hzv, if_neg (not_le.mpr hz0_neg), dist_self]
        exact hε
    · -- w 0 > 0, w 1 = 0: theta w = 0
      have htw : theta w = 0 := by
        unfold theta; rw [if_neg hv, if_pos (le_of_lt hu_pos)]
      rw [ContinuousWithinAt, htw, Metric.tendsto_nhds]
      intro ε hε
      have htan : Tendsto (fun t : ℝ => Real.pi / 2 - Real.arctan t) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => Real.pi / 2 - Real.arctan t) atTop (𝓝 (Real.pi / 2 - Real.pi / 2)) :=
          tendsto_const_nhds.sub (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
        convert h1 using 1; ring
      rw [Metric.tendsto_nhds] at htan
      obtain ⟨M, hM⟩ := (Filter.eventually_atTop.mp (htan ε hε))
      let M' := max M 1
      have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hδ_pos : 0 < min (w 0 / 2) ((w 0 / 2) / M') := by
        apply lt_min <;> positivity
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds w hδ_pos),
        self_mem_nhdsWithin] with z hz ⟨hz_hp, _⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h0 : |z 0 - w 0| < w 0 / 2 := by
        calc |z 0 - w 0| = ‖(z - w) 0‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖z - w‖ := PiLp.norm_apply_le (z - w) 0
          _ < min (w 0 / 2) ((w 0 / 2) / M') := hz
          _ ≤ w 0 / 2 := min_le_left _ _
      have hz0_gt : w 0 / 2 < z 0 := by linarith [(abs_lt.mp h0).1]
      have hz0_pos : 0 ≤ z 0 := by linarith
      by_cases hzv : 0 < z 1
      · have h1 : z 1 < (w 0 / 2) / M' := by
          calc z 1 = |z 1 - w 1| := by rw [hv0, sub_zero, abs_of_pos hzv]
            _ = ‖(z - w) 1‖ := by simp [Real.norm_eq_abs]
            _ ≤ ‖z - w‖ := PiLp.norm_apply_le (z - w) 1
            _ < min (w 0 / 2) ((w 0 / 2) / M') := hz
            _ ≤ (w 0 / 2) / M' := min_le_right _ _
        have hdiv : M ≤ z 0 / z 1 := by
          have h1' : z 1 * M' < w 0 / 2 := (lt_div_iff₀ hM'_pos).mp h1
          have h2' : M' ≤ z 0 / z 1 := by
            rw [le_div_iff₀ hzv]; linarith
          exact le_trans (le_max_left _ _) h2'
        unfold theta; rw [if_pos hzv]
        exact hM (z 0 / z 1) hdiv
      · unfold theta; rw [if_neg hzv, if_pos hz0_pos, dist_self]
        exact hε

noncomputable def q0 (w : E2) : ℝ :=
  if r2 w = 0 then 0 else (w 0 ^ 3 - 3 * w 0 * w 1 ^ 2) / r2 w

noncomputable def q1 (w : E2) : ℝ :=
  if r2 w = 0 then 0 else (3 * w 0 ^ 2 * w 1 - w 1 ^ 3) / r2 w

noncomputable def zCoord (w : E2) : ℝ :=
  r2 w / (1 + r2 w) * theta w

noncomputable def Phi (w : E2) : E3 :=
  mk3 (q0 w) (q1 w) (zCoord w)

lemma q0_sq_add_q1_sq (w : E2) : q0 w ^ 2 + q1 w ^ 2 = r2 w := by
  unfold q0 q1
  by_cases h : r2 w = 0
  · simp [h]
  · simp only [if_neg h]
    unfold r2 at h ⊢
    field_simp
    ring

lemma abs_q0_le_norm (w : E2) : |q0 w| ≤ ‖w‖ := by
  have h : q0 w ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← r2_eq_norm_sq, ← q0_sq_add_q1_sq]; nlinarith [sq_nonneg (q1 w)]
  rw [← sq_abs (q0 w)] at h
  nlinarith [abs_nonneg (q0 w), norm_nonneg w]

lemma abs_q1_le_norm (w : E2) : |q1 w| ≤ ‖w‖ := by
  have h : q1 w ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← r2_eq_norm_sq, ← q0_sq_add_q1_sq]; nlinarith [sq_nonneg (q0 w)]
  rw [← sq_abs (q1 w)] at h
  nlinarith [abs_nonneg (q1 w), norm_nonneg w]

lemma norm_le_norm_Phi (w : E2) : ‖w‖ ≤ ‖Phi w‖ := by
  have h : ‖w‖ ^ 2 ≤ ‖Phi w‖ ^ 2 := by
    rw [E3_norm_sq, ← r2_eq_norm_sq]
    simp only [Phi, mk3_0, mk3_1, mk3_2]
    rw [q0_sq_add_q1_sq]
    nlinarith [sq_nonneg (zCoord w)]
  nlinarith [norm_nonneg w, norm_nonneg (Phi w)]

lemma norm_Phi_sq_le (w : E2) : ‖Phi w‖ ^ 2 ≤ ‖w‖ ^ 2 + Real.pi ^ 2 := by
  rw [E3_norm_sq, ← r2_eq_norm_sq]
  simp only [Phi, mk3_0, mk3_1, mk3_2]
  rw [q0_sq_add_q1_sq]
  have hz0 : 0 ≤ zCoord w := mul_nonneg (div_nonneg (r2_nonneg w) (by linarith [r2_nonneg w])) (theta_nonneg w)
  have hzpi : zCoord w ≤ Real.pi := by
    unfold zCoord
    have hfrac : r2 w / (1 + r2 w) ≤ 1 := (div_le_one (by linarith [r2_nonneg w])).mpr (by linarith)
    nlinarith [theta_nonneg w, theta_le_pi w]
  nlinarith

lemma continuous_q0 : Continuous q0 := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds 0 hε] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have h0 : q0 0 = 0 := by unfold q0; simp [r2]
    rw [h0, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (abs_q0_le_norm z) hz
  · have hr : r2 w ≠ 0 := ne_of_gt (r2_pos_of_ne_zero hw)
    have heq : q0 =ᶠ[𝓝 w] fun z => (z 0 ^ 3 - 3 * z 0 * z 1 ^ 2) / r2 z := by
      have hopen : IsOpen {z : E2 | r2 z ≠ 0} := isOpen_ne.preimage continuous_r2
      filter_upwards [hopen.mem_nhds hr] with z hz
      unfold q0; exact if_neg hz
    refine ContinuousAt.congr ?_ heq.symm
    have hnum : ContinuousAt (fun z : E2 => z 0 ^ 3 - 3 * z 0 * z 1 ^ 2) w := by fun_prop
    exact hnum.div continuous_r2.continuousAt hr

lemma continuous_q1 : Continuous q1 := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds 0 hε] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have h0 : q1 0 = 0 := by unfold q1; simp [r2]
    rw [h0, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (abs_q1_le_norm z) hz
  · have hr : r2 w ≠ 0 := ne_of_gt (r2_pos_of_ne_zero hw)
    have heq : q1 =ᶠ[𝓝 w] fun z => (3 * z 0 ^ 2 * z 1 - z 1 ^ 3) / r2 z := by
      have hopen : IsOpen {z : E2 | r2 z ≠ 0} := isOpen_ne.preimage continuous_r2
      filter_upwards [hopen.mem_nhds hr] with z hz
      unfold q1; exact if_neg hz
    refine ContinuousAt.congr ?_ heq.symm
    have hnum : ContinuousAt (fun z : E2 => 3 * z 0 ^ 2 * z 1 - z 1 ^ 3) w := by fun_prop
    exact hnum.div continuous_r2.continuousAt hr

lemma continuousOn_zCoord : ContinuousOn zCoord halfPlane := by
  intro w hw
  by_cases h0 : w = 0
  · subst h0
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < min 1 (ε / Real.pi) := lt_min zero_lt_one (div_pos hε Real.pi_pos)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz0 : zCoord 0 = 0 := by unfold zCoord; simp [r2]
    rw [hz0, Real.dist_eq, sub_zero]
    have hnn : 0 ≤ zCoord z := mul_nonneg (div_nonneg (r2_nonneg z) (by linarith [r2_nonneg z])) (theta_nonneg z)
    rw [abs_of_nonneg hnn]
    have h1 : ‖z‖ < 1 := lt_of_lt_of_le hz (min_le_left _ _)
    have h2 : ‖z‖ < ε / Real.pi := lt_of_lt_of_le hz (min_le_right _ _)
    have hr_le : r2 z ≤ ‖z‖ := by rw [r2_eq_norm_sq]; nlinarith [norm_nonneg z]
    have hfrac : r2 z / (1 + r2 z) ≤ r2 z :=
      div_le_self (r2_nonneg z) (by linarith [r2_nonneg z])
    have hpi : r2 z * Real.pi < ε := by
      have := (lt_div_iff₀ Real.pi_pos).mp h2
      nlinarith [Real.pi_pos]
    unfold zCoord
    exact lt_of_le_of_lt (mul_le_mul hfrac (theta_le_pi z) (theta_nonneg z) (r2_nonneg z)) hpi
  · have hmem : w ∈ halfPlane \ {0} := ⟨hw, h0⟩
    have hnhds : 𝓝[halfPlane] w = 𝓝[halfPlane \ {0}] w := by
      refine nhdsWithin_eq_iff_eventuallyEq.mpr ?_
      have hopen : IsOpen ({0}ᶜ : Set E2) := isClosed_singleton.isOpen_compl
      filter_upwards [hopen.mem_nhds h0] with z hz
      exact propext ⟨fun h => ⟨h, hz⟩, fun h => h.1⟩
    rw [ContinuousWithinAt, hnhds]
    have hfrac : ContinuousAt (fun z : E2 => r2 z / (1 + r2 z)) w :=
      continuous_r2.continuousAt.div (continuousAt_const.add continuous_r2.continuousAt)
        (by linarith [r2_nonneg w])
    exact hfrac.continuousWithinAt.mul (continuousOn_theta w hmem)

lemma continuousOn_Phi : ContinuousOn Phi halfPlane :=
  continuousOn_mk3 continuous_q0.continuousOn continuous_q1.continuousOn continuousOn_zCoord

lemma Phi_injOn_halfPlane : InjOn Phi halfPlane := by
  intro w₁ hw₁ w₂ hw₂ hEq
  have hq0 : q0 w₁ = q0 w₂ := congrArg (fun p => p 0) hEq
  have hq1 : q1 w₁ = q1 w₂ := congrArg (fun p => p 1) hEq
  have hz : zCoord w₁ = zCoord w₂ := congrArg (fun p => p 2) hEq
  have hr : r2 w₁ = r2 w₂ := by
    rw [← q0_sq_add_q1_sq, ← q0_sq_add_q1_sq, hq0, hq1]
  by_cases hr0 : r2 w₁ = 0
  · have h1 : w₁ = 0 := (r2_eq_zero_iff w₁).mp hr0
    have h2 : w₂ = 0 := (r2_eq_zero_iff w₂).mp (hr.symm.trans hr0)
    rw [h1, h2]
  · have hr_pos : 0 < r2 w₁ := lt_of_le_of_ne (r2_nonneg w₁) (Ne.symm hr0)
    have hfrac_pos : 0 < r2 w₁ / (1 + r2 w₁) := div_pos hr_pos (by linarith)
    have ht : theta w₁ = theta w₂ := by
      unfold zCoord at hz
      rw [← hr] at hz
      exact mul_left_cancel₀ (ne_of_gt hfrac_pos) hz
    by_cases hv1 : 0 < w₁ 1
    · have ht1_pos : 0 < theta w₁ := theta_pos_of_openHP hv1
      have ht1_lt : theta w₁ < Real.pi := theta_lt_pi_of_openHP hv1
      have hv2 : 0 < w₂ 1 := by
        by_contra h
        have ht2 : theta w₂ = 0 ∨ theta w₂ = Real.pi := by
          unfold theta; rw [if_neg h]; split_ifs <;> simp
        rcases ht2 with h2 | h2 <;> linarith
      unfold theta at ht
      rw [if_pos hv1, if_pos hv2] at ht
      have harc : Real.arctan (w₁ 0 / w₁ 1) = Real.arctan (w₂ 0 / w₂ 1) := by linarith
      have hdiv : w₁ 0 / w₁ 1 = w₂ 0 / w₂ 1 := Real.arctan_injective harc
      set c := w₁ 0 / w₁ 1
      have hw10 : w₁ 0 = c * w₁ 1 := (div_eq_iff (ne_of_gt hv1)).mp rfl
      have hw20 : w₂ 0 = c * w₂ 1 := (div_eq_iff (ne_of_gt hv2)).mp hdiv.symm
      have hsq : (c ^ 2 + 1) * w₁ 1 ^ 2 = (c ^ 2 + 1) * w₂ 1 ^ 2 := by
        unfold r2 at hr; rw [hw10, hw20] at hr; linarith
      have hv_eq : w₁ 1 = w₂ 1 := by
        have hsq' : w₁ 1 ^ 2 = w₂ 1 ^ 2 := mul_left_cancel₀ (by positivity) hsq
        nlinarith
      exact E2_ext (by rw [hw10, hw20, hv_eq]) hv_eq
    · have hv10 : w₁ 1 = 0 := le_antisymm (not_lt.mp hv1) hw₁
      have hu1_ne : w₁ 0 ≠ 0 := by
        intro h0; exact hr0 (by unfold r2; simp [h0, hv10])
      rcases lt_or_gt_of_ne hu1_ne with hu1_neg | hu1_pos
      · have ht1 : theta w₁ = Real.pi := by
          unfold theta; rw [if_neg hv1, if_neg (not_le.mpr hu1_neg)]
        have hv2 : ¬ 0 < w₂ 1 := fun h => ne_of_lt (theta_lt_pi_of_openHP h) (ht.symm.trans ht1)
        have hv20 : w₂ 1 = 0 := le_antisymm (not_lt.mp hv2) hw₂
        have hu2_neg : w₂ 0 < 0 := by
          by_contra h
          have ht2 : theta w₂ = 0 := by unfold theta; rw [if_neg hv2, if_pos (not_lt.mp h)]
          linarith [Real.pi_pos]
        have hu_eq : w₁ 0 = w₂ 0 := by
          unfold r2 at hr; rw [hv10, hv20] at hr; nlinarith
        exact E2_ext hu_eq (by rw [hv10, hv20])
      · have ht1 : theta w₁ = 0 := by
          unfold theta; rw [if_neg hv1, if_pos (le_of_lt hu1_pos)]
        have hv2 : ¬ 0 < w₂ 1 := fun h => ne_of_gt (theta_pos_of_openHP h) (ht.symm.trans ht1)
        have hv20 : w₂ 1 = 0 := le_antisymm (not_lt.mp hv2) hw₂
        have hu2_nonneg : 0 ≤ w₂ 0 := by
          by_contra h
          have ht2 : theta w₂ = Real.pi := by unfold theta; rw [if_neg hv2, if_neg h]
          linarith [Real.pi_pos]
        have hu_eq : w₁ 0 = w₂ 0 := by
          unfold r2 at hr; rw [hv10, hv20] at hr; nlinarith
        exact E2_ext hu_eq (by rw [hv10, hv20])

/-! ### Surface `Surf`, closedness of `Phi '' halfPlane`, and global homeomorphism -/

def Surf : Set E3 := Phi '' openHP

lemma isClosedMap_Phi_hp : IsClosedMap (fun w : halfPlane => Phi w.1) := by
  intro C hC
  rw [← closure_eq_iff_isClosed]
  apply Subset.antisymm _ subset_closure
  intro y hy
  rw [mem_closure_iff_seq_limit] at hy
  obtain ⟨u, hu_mem, hu_lim⟩ := hy
  choose w hwC hwEq using hu_mem
  have hbdd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_lim 1 zero_lt_one
    refine ⟨max (‖y‖ + 1) ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun n => ‖u n‖)), fun n => ?_⟩
    by_cases hn : n ≤ N
    · exact le_trans (Finset.le_sup' (f := fun n => ‖u n‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
        (le_max_right _ _)
    · have h1 : ‖u n - y‖ < 1 := by simpa [dist_eq_norm] using hN n (le_of_not_ge hn)
      have h2 : ‖u n‖ ≤ ‖u n - y‖ + ‖y‖ := by
        calc ‖u n‖ = ‖(u n - y) + y‖ := by abel_nf
          _ ≤ ‖u n - y‖ + ‖y‖ := norm_add_le _ _
      exact le_trans (by linarith) (le_max_left _ _)
  obtain ⟨M, hM⟩ := hbdd
  have hcomp : IsCompact ((Subtype.val '' C) ∩ closedBall (0 : E2) M) := by
    refine (isCompact_closedBall (0 : E2) M).inter_left ?_
    exact isClosed_halfPlane.isClosedEmbedding_subtypeVal.isClosedMap C hC
  have hw_in : ∀ n, (w n).1 ∈ (Subtype.val '' C) ∩ closedBall (0 : E2) M := by
    intro n
    refine ⟨⟨w n, hwC n, rfl⟩, ?_⟩
    rw [mem_closedBall_zero_iff]
    have hEqn : Phi (w n).1 = u n := hwEq n
    exact le_trans (norm_le_norm_Phi (w n).1) (by rw [hEqn]; exact hM n)
  obtain ⟨x, ⟨⟨w₀, hw₀C, rfl⟩, _⟩, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hw_in
  have hPhi_lim : Tendsto (fun n => Phi (w (φ n)).1) atTop (𝓝 (Phi w₀.1)) := by
    have hcont : ContinuousAt (fun z : halfPlane => Phi z.1) w₀ :=
      (continuousOn_iff_continuous_domRestrict.mp continuousOn_Phi).continuousAt
    have hsub : Tendsto (fun n => w (φ n)) atTop (𝓝 w₀) :=
      tendsto_subtype_rng.mpr hφ_lim
    exact hcont.tendsto.comp hsub
  have hu_sub : Tendsto (fun n => Phi (w (φ n)).1) atTop (𝓝 y) := by
    have hfn : (fun n => Phi (w (φ n)).1) = fun n => u (φ n) := funext fun n => hwEq (φ n)
    rw [hfn]
    exact hu_lim.comp hφ_mono.tendsto_atTop
  have hyEq : Phi w₀.1 = y := tendsto_nhds_unique hPhi_lim hu_sub
  exact ⟨w₀, hw₀C, hyEq⟩

lemma isClosed_Phi_halfPlane : IsClosed (Phi '' halfPlane) := by
  have h := isClosedMap_Phi_hp Set.univ isClosed_univ
  convert h using 1
  ext y; simp

lemma closure_Surf_eq : closure Surf = Phi '' halfPlane := by
  apply Subset.antisymm
  · exact closure_minimal (image_mono openHP_subset_halfPlane) isClosed_Phi_halfPlane
  · rintro _ ⟨w, hw, rfl⟩
    rw [mem_closure_iff_seq_limit]
    let seq : ℕ → E2 := fun n => mk2 (w 0) (w 1 + 1 / ((n : ℝ) + 1))
    have hw' : 0 ≤ w 1 := hw
    refine ⟨fun n => Phi (seq n), fun n => ⟨seq n, by change 0 < w 1 + 1 / ((n : ℝ) + 1); positivity, rfl⟩, ?_⟩
    have hseq_lim : Tendsto seq atTop (𝓝 w) := by
      have hw_eq : mk2 (w 0) (w 1) = w := E2_ext rfl rfl
      rw [← hw_eq]
      refine continuous_mk2.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds ?_)
      have h1 : Tendsto (fun n : ℕ => w 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (w 1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1
    have hseq_hp : ∀ n, seq n ∈ halfPlane := fun n => by
      change 0 ≤ w 1 + 1 / ((n : ℝ) + 1); positivity
    exact (continuousOn_Phi w hw).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim (Eventually.of_forall hseq_hp))

lemma Phi_mem_closure_Surf {w : E2} (hw : w ∈ halfPlane) : Phi w ∈ closure Surf := by
  rw [closure_Surf_eq]; exact ⟨w, hw, rfl⟩

lemma Phi_mem_Surf_iff {w : E2} (hw : w ∈ halfPlane) : Phi w ∈ Surf ↔ 0 < w 1 := by
  constructor
  · rintro ⟨w', hw', hEq⟩
    have := Phi_injOn_halfPlane (openHP_subset_halfPlane hw') hw hEq
    rwa [← this]
  · intro hv; exact ⟨w, hv, rfl⟩

noncomputable def PhiHomeo : halfPlane ≃ₜ closure Surf := by
  let f : halfPlane → closure Surf := fun w => ⟨Phi w.1, Phi_mem_closure_Surf w.2⟩
  have hf_cont : Continuous f :=
    (continuousOn_iff_continuous_domRestrict.mp continuousOn_Phi).subtype_mk _
  have hf_inj : Function.Injective f := fun a b h =>
    Subtype.ext (Phi_injOn_halfPlane a.2 b.2 (congrArg Subtype.val h))
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [closure_Surf_eq] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨⟨w, hw⟩, rfl⟩
  let e : halfPlane ≃ closure Surf := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine
    { toFun := f
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      continuous_toFun := hf_cont
      continuous_invFun := ?_ }
  rw [continuous_iff_isClosed]
  intro C hC
  have himg : e.symm ⁻¹' C = f '' C := by
    ext y
    constructor
    · intro hy; exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      show e.symm (e x) ∈ C
      simpa using hx
  change IsClosed (e.symm ⁻¹' C)
  rw [himg]
  have hcl : IsClosed (Phi '' (Subtype.val '' C)) := by
    have := isClosedMap_Phi_hp C hC
    convert this using 1
    ext z; simp
  rw [isClosed_induced_iff]
  refine ⟨Phi '' (Subtype.val '' C), hcl, ?_⟩
  ext ⟨y, hy⟩
  simp only [Set.mem_preimage, Set.mem_image, Subtype.exists, f]
  constructor
  · rintro ⟨_, ⟨w, hw, hwC, rfl⟩, hEq⟩
    exact ⟨w, hw, hwC, Subtype.ext hEq⟩
  · rintro ⟨w, hw, hwC, hEq⟩
    exact ⟨w, ⟨w, hw, hwC, rfl⟩, congrArg Subtype.val hEq⟩

lemma PhiHomeo_apply (w : halfPlane) : (PhiHomeo w).1 = Phi w.1 := rfl

lemma Phi_PhiHomeo_symm (p : closure Surf) : Phi (PhiHomeo.symm p).1 = p.1 := by
  have := PhiHomeo.apply_symm_apply p
  exact congrArg Subtype.val this

lemma Surf_nonempty : Surf.Nonempty := ⟨Phi (mk2 0 1), mk2 0 1, by simp [openHP], rfl⟩

lemma boundary_nonempty : (closure Surf \ Surf).Nonempty := by
  refine ⟨Phi 0, Phi_mem_closure_Surf (by simp [halfPlane]), ?_⟩
  rw [Phi_mem_Surf_iff (by simp [halfPlane])]
  simp

/-! ### Part 1: `IsC0SurfaceWithBoundary Surf` -/

lemma isC0SurfaceWithBoundary_Surf : IsC0SurfaceWithBoundary Surf := by
  intro p
  refine ⟨Set.univ, isOpen_univ, Phi, fun x hx => Phi_mem_closure_Surf hx.2, ?_, ?_, ?_⟩
  · let eU : ↥(Set.univ ∩ halfPlane) ≃ₜ halfPlane :=
      { toFun := fun x => ⟨x.1, x.2.2⟩
        invFun := fun x => ⟨x.1, trivial, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    exact (eU.trans PhiHomeo).isOpenEmbedding
  · intro x hx
    exact Phi_mem_Surf_iff hx.2
  · refine ⟨⟨(PhiHomeo.symm p).1, trivial, (PhiHomeo.symm p).2⟩, ?_⟩
    exact Subtype.ext (Phi_PhiHomeo_symm p)

/-! ### Part 2: `IsC1Curve (closure Surf \ Surf)` -/

noncomputable def gammaZ (u : ℝ) : ℝ :=
  if 0 ≤ u then 0 else Real.pi * (u ^ 2 / (1 + u ^ 2))

noncomputable def gammaZDeriv (u : ℝ) : ℝ :=
  if 0 ≤ u then 0 else Real.pi * (2 * u / (1 + u ^ 2) ^ 2)

lemma hasDerivAt_gammaZ (u : ℝ) : HasDerivAt gammaZ (gammaZDeriv u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have heq : gammaZ =ᶠ[𝓝 u] fun t => Real.pi * (t ^ 2 / (1 + t ^ 2)) := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with t ht
      unfold gammaZ; exact if_neg (not_le.mpr ht)
    have hd : HasDerivAt (fun t : ℝ => Real.pi * (t ^ 2 / (1 + t ^ 2)))
        (Real.pi * (2 * u / (1 + u ^ 2) ^ 2)) u := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := h1.const_add 1
      have h3 := (h1.div h2 (by positivity)).const_mul Real.pi
      have hval : Real.pi * ((2 * u * (1 + u ^ 2) - u ^ 2 * (2 * u)) / (1 + u ^ 2) ^ 2) =
          Real.pi * (2 * u / (1 + u ^ 2) ^ 2) := by
        have hpos : (1 + u ^ 2) ^ 2 ≠ 0 := by positivity
        field_simp; ring
      rwa [hval] at h3
    unfold gammaZDeriv; rw [if_neg (not_le.mpr hu)]
    exact hd.congr_of_eventuallyEq heq
  · unfold gammaZDeriv; rw [if_pos le_rfl]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (div_pos hε Real.pi_pos)),
      self_mem_nhdsWithin] with t ht ht0
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have h0 : gammaZ 0 = 0 := by unfold gammaZ; simp
    rw [zero_add, h0, sub_zero, Real.dist_eq, sub_zero, smul_eq_mul]
    by_cases ht_ge : 0 ≤ t
    · unfold gammaZ; rw [if_pos ht_ge, mul_zero, abs_zero]; exact hε
    · unfold gammaZ; rw [if_neg ht_ge]
      have hden : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
      have hcalc : |t⁻¹ * (Real.pi * (t ^ 2 / (1 + t ^ 2)))| = Real.pi * |t| / (1 + t ^ 2) := by
        have ht_ne : t ≠ 0 := ht0
        have : t⁻¹ * (Real.pi * (t ^ 2 / (1 + t ^ 2))) = Real.pi * t / (1 + t ^ 2) := by
          field_simp
        rw [this, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by linarith : 0 < 1 + t ^ 2)]
      rw [hcalc]
      calc Real.pi * |t| / (1 + t ^ 2) ≤ Real.pi * |t| := div_le_self (by positivity) hden
        _ < Real.pi * (ε / Real.pi) := mul_lt_mul_of_pos_left ht Real.pi_pos
        _ = ε := mul_div_cancel₀ ε (ne_of_gt Real.pi_pos)
  · have heq : gammaZ =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
      unfold gammaZ; exact if_pos (le_of_lt ht)
    unfold gammaZDeriv; rw [if_pos (le_of_lt hu)]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq

lemma continuous_gammaZDeriv : Continuous gammaZDeriv := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have heq : gammaZDeriv =ᶠ[𝓝 u] fun t => Real.pi * (2 * t / (1 + t ^ 2) ^ 2) := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with t ht
      unfold gammaZDeriv; exact if_neg (not_le.mpr ht)
    refine ContinuousAt.congr ?_ heq.symm
    have : ContinuousAt (fun t : ℝ => Real.pi * (2 * t / (1 + t ^ 2) ^ 2)) u := by
      refine continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).div ?_ (by positivity))
      fun_prop
    exact this
  · rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have h0 : gammaZDeriv 0 = 0 := by unfold gammaZDeriv; simp
    rw [h0]
    filter_upwards [Metric.ball_mem_nhds 0 (div_pos hε (by positivity : 0 < 2 * Real.pi))] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    rw [Real.dist_eq, sub_zero]
    by_cases ht_ge : 0 ≤ t
    · unfold gammaZDeriv; rw [if_pos ht_ge, abs_zero]; exact hε
    · unfold gammaZDeriv; rw [if_neg ht_ge]
      have hden : 1 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
      rw [abs_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos two_pos,
        abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 2)]
      calc Real.pi * (2 * |t| / (1 + t ^ 2) ^ 2)
          ≤ Real.pi * (2 * |t|) := mul_le_mul_of_nonneg_left (div_le_self (by positivity) hden) (le_of_lt Real.pi_pos)
        _ = 2 * Real.pi * |t| := by ring
        _ < 2 * Real.pi * (ε / (2 * Real.pi)) := mul_lt_mul_of_pos_left ht (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
  · have heq : gammaZDeriv =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
      unfold gammaZDeriv; exact if_pos (le_of_lt ht)
    exact continuousAt_const.congr heq.symm

noncomputable def gamma (u : ℝ) : E3 := mk3 u 0 (gammaZ u)

lemma Phi_mk2_zero (u : ℝ) : Phi (mk2 u 0) = gamma u := by
  apply E3_ext
  · simp only [Phi, gamma, mk3_0, q0]
    by_cases h : r2 (mk2 u 0) = 0
    · have hu : u = 0 := by unfold r2 at h; simp at h; nlinarith
      rw [if_pos h, hu]
    · rw [if_neg h]; unfold r2; simp only [mk2_0, mk2_1]
      have h' : u ^ 2 + 0 ^ 2 ≠ 0 := by unfold r2 at h; simpa using h
      field_simp; ring
  · simp only [Phi, gamma, mk3_1, q1]
    split_ifs <;> simp [mk2_0, mk2_1]
  · simp only [Phi, gamma, mk3_2, zCoord, gammaZ, theta]
    have hlt : ¬ (0 < (mk2 u 0) 1) := by simp
    rw [if_neg hlt]
    simp only [mk2_0, r2, mk2_1]
    by_cases h : 0 ≤ u
    · simp [h]
    · simp [h]; ring

lemma boundary_eq_range_gamma : closure Surf \ Surf = Set.range gamma := by
  ext p
  constructor
  · rintro ⟨hp_cl, hp_not⟩
    rw [closure_Surf_eq] at hp_cl
    obtain ⟨w, hw, rfl⟩ := hp_cl
    have hv0 : w 1 = 0 := by
      have h := (Phi_mem_Surf_iff hw).not.mp hp_not
      exact le_antisymm (not_lt.mp h) hw
    refine ⟨w 0, ?_⟩
    rw [← Phi_mk2_zero]
    congr 1
    exact E2_ext rfl hv0.symm
  · rintro ⟨u, rfl⟩
    rw [← Phi_mk2_zero]
    refine ⟨Phi_mem_closure_Surf (by simp [halfPlane]), ?_⟩
    rw [Phi_mem_Surf_iff (by simp [halfPlane])]
    simp

lemma isC1Curve_boundary : IsC1Curve (closure Surf \ Surf) := by
  intro p
  have hmem : ∀ t ∈ (Set.univ : Set ℝ), gamma t ∈ closure Surf \ Surf := fun t _ => by
    rw [boundary_eq_range_gamma]; exact ⟨t, rfl⟩
  have hcontDiff : ContDiff ℝ 1 gamma := by
    rw [contDiff_one_iff_deriv]
    have hd : ∀ t : ℝ, HasDerivAt gamma (mk3 1 0 (gammaZDeriv t)) t := by
      intro t
      have h0 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      have h1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
      have h2 : HasDerivAt gammaZ (gammaZDeriv t) t := hasDerivAt_gammaZ t
      have hpi : HasDerivAt (fun x : ℝ => ![x, 0, gammaZ x]) ![1, 0, gammaZDeriv t] t := by
        rw [hasDerivAt_pi]
        intro i; fin_cases i <;> assumption
      exact toE3CLM.hasFDerivAt.comp_hasDerivAt t hpi
    refine ⟨fun t => (hd t).differentiableAt, ?_⟩
    have hder : deriv gamma = fun t => mk3 1 0 (gammaZDeriv t) :=
      funext fun t => (hd t).deriv
    rw [hder]
    exact continuous_mk3 continuous_const continuous_const continuous_gammaZDeriv
  refine ⟨Set.univ, isOpen_univ, gamma, hcontDiff.contDiffOn, hmem, ?_, ?_, ?_⟩
  · intro t _
    have h0 : HasDerivAt (fun x : ℝ => (gamma x) 0) 1 t := hasDerivAt_id t
    have hcomp : HasDerivAt (fun x : ℝ => (gamma x) 0) ((deriv gamma t) 0) t :=
      (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        (hcontDiff.differentiable (by norm_num) t).hasDerivAt
    have heq : (deriv gamma t) 0 = 1 := hcomp.unique h0
    intro hz
    rw [hz] at heq
    norm_num at heq
  · let e : (Set.univ : Set ℝ) ≃ₜ ↥(closure Surf \ Surf) :=
      { toFun := fun t => ⟨gamma t.1, hmem t.1 t.2⟩
        invFun := fun q => ⟨q.1 0, trivial⟩
        left_inv := fun t => by ext; rfl
        right_inv := fun q => by
          ext : 1
          obtain ⟨u, hu⟩ : q.1 ∈ Set.range gamma := boundary_eq_range_gamma ▸ q.2
          have hq0 : q.1 0 = u := by rw [← hu]; rfl
          dsimp only
          rw [hq0, hu]
        continuous_toFun := hcontDiff.continuous.comp continuous_subtype_val |>.subtype_mk _
        continuous_invFun := ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val).subtype_mk _ }
    exact e.isOpenEmbedding
  · obtain ⟨u, hu⟩ : p.1 ∈ Set.range gamma := boundary_eq_range_gamma ▸ p.2
    exact ⟨⟨u, trivial⟩, Subtype.ext hu⟩

/-! ### Part 3: Normal vector field `N` and `IsC1SurfaceWithNormal Surf N` -/

noncomputable def Vvec (w : E2) : E3 :=
  mk3
    (q1 w / (1 + r2 w) - 6 * theta w * q0 w / (1 + r2 w) ^ 2)
    (-q0 w / (1 + r2 w) - 6 * theta w * q1 w / (1 + r2 w) ^ 2)
    3

lemma Vvec_norm_ge_three (w : E2) : 3 ≤ ‖Vvec w‖ := by
  have h : (3 : ℝ) ^ 2 ≤ ‖Vvec w‖ ^ 2 := by
    rw [E3_norm_sq]; simp only [Vvec, mk3_0, mk3_1, mk3_2]
    nlinarith [sq_nonneg (q1 w / (1 + r2 w) - 6 * theta w * q0 w / (1 + r2 w) ^ 2),
               sq_nonneg (-q0 w / (1 + r2 w) - 6 * theta w * q1 w / (1 + r2 w) ^ 2)]
  nlinarith [norm_nonneg (Vvec w)]

lemma Vvec_ne_zero (w : E2) : Vvec w ≠ 0 := by
  intro h; have := Vvec_norm_ge_three w; rw [h, norm_zero] at this; linarith

lemma Vvec_sub_bound (w : E2) :
    ‖Vvec w - mk3 0 0 3‖ ≤ 2 * (1 + 6 * Real.pi) * (‖w‖ / (1 + ‖w‖ ^ 2)) := by
  have hden : 1 ≤ 1 + r2 w := by linarith [r2_nonneg w]
  have hden_pos : 0 < 1 + r2 w := by linarith
  have ht : |theta w| ≤ Real.pi := by
    rw [abs_of_nonneg (theta_nonneg w)]; exact theta_le_pi w
  have hb0 : |Vvec w 0| ≤ (1 + 6 * Real.pi) * (‖w‖ / (1 + ‖w‖ ^ 2)) := by
    simp only [Vvec, mk3_0]
    calc |q1 w / (1 + r2 w) - 6 * theta w * q0 w / (1 + r2 w) ^ 2|
        ≤ |q1 w / (1 + r2 w)| + |6 * theta w * q0 w / (1 + r2 w) ^ 2| := abs_sub _ _
      _ = |q1 w| / (1 + r2 w) + 6 * |theta w| * |q0 w| / (1 + r2 w) ^ 2 := by
          rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
            abs_of_pos hden_pos, abs_of_pos (pow_pos hden_pos 2)]
      _ ≤ ‖w‖ / (1 + r2 w) + 6 * Real.pi * ‖w‖ / (1 + r2 w) := by
          have h1 : |q1 w| / (1 + r2 w) ≤ ‖w‖ / (1 + r2 w) :=
            div_le_div_of_nonneg_right (abs_q1_le_norm w) (le_of_lt hden_pos)
          have h2 : 6 * |theta w| * |q0 w| / (1 + r2 w) ^ 2 ≤ 6 * Real.pi * ‖w‖ / (1 + r2 w) := by
            calc 6 * |theta w| * |q0 w| / (1 + r2 w) ^ 2
                ≤ 6 * Real.pi * ‖w‖ / (1 + r2 w) ^ 2 := by
                  apply div_le_div_of_nonneg_right _ (by positivity)
                  have := mul_le_mul ht (abs_q0_le_norm w) (abs_nonneg _) (le_of_lt Real.pi_pos)
                  linarith
              _ ≤ 6 * Real.pi * ‖w‖ / (1 + r2 w) := by
                  apply div_le_div_of_nonneg_left (by positivity) hden_pos
                  nlinarith
          linarith
      _ = (1 + 6 * Real.pi) * (‖w‖ / (1 + ‖w‖ ^ 2)) := by rw [r2_eq_norm_sq]; ring
  have hb1 : |Vvec w 1| ≤ (1 + 6 * Real.pi) * (‖w‖ / (1 + ‖w‖ ^ 2)) := by
    simp only [Vvec, mk3_1]
    calc |-q0 w / (1 + r2 w) - 6 * theta w * q1 w / (1 + r2 w) ^ 2|
        ≤ |-q0 w / (1 + r2 w)| + |6 * theta w * q1 w / (1 + r2 w) ^ 2| := abs_sub _ _
      _ = |q0 w| / (1 + r2 w) + 6 * |theta w| * |q1 w| / (1 + r2 w) ^ 2 := by
          rw [abs_div, abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
            abs_of_pos hden_pos, abs_of_pos (pow_pos hden_pos 2)]
      _ ≤ ‖w‖ / (1 + r2 w) + 6 * Real.pi * ‖w‖ / (1 + r2 w) := by
          have h1 : |q0 w| / (1 + r2 w) ≤ ‖w‖ / (1 + r2 w) :=
            div_le_div_of_nonneg_right (abs_q0_le_norm w) (le_of_lt hden_pos)
          have h2 : 6 * |theta w| * |q1 w| / (1 + r2 w) ^ 2 ≤ 6 * Real.pi * ‖w‖ / (1 + r2 w) := by
            calc 6 * |theta w| * |q1 w| / (1 + r2 w) ^ 2
                ≤ 6 * Real.pi * ‖w‖ / (1 + r2 w) ^ 2 := by
                  apply div_le_div_of_nonneg_right _ (by positivity)
                  have := mul_le_mul ht (abs_q1_le_norm w) (abs_nonneg _) (le_of_lt Real.pi_pos)
                  linarith
              _ ≤ 6 * Real.pi * ‖w‖ / (1 + r2 w) := by
                  apply div_le_div_of_nonneg_left (by positivity) hden_pos
                  nlinarith
          linarith
      _ = (1 + 6 * Real.pi) * (‖w‖ / (1 + ‖w‖ ^ 2)) := by rw [r2_eq_norm_sq]; ring
  set B := (1 + 6 * Real.pi) * (‖w‖ / (1 + ‖w‖ ^ 2))
  have hB : 0 ≤ B := by positivity
  have hsq : ‖Vvec w - mk3 0 0 3‖ ^ 2 ≤ (2 * B) ^ 2 := by
    rw [E3_norm_sq]
    have h2 : (Vvec w - mk3 0 0 3) 2 = 0 := by simp [Vvec]
    have h0' : (Vvec w - mk3 0 0 3) 0 = Vvec w 0 := by simp
    have h1' : (Vvec w - mk3 0 0 3) 1 = Vvec w 1 := by simp
    rw [h0', h1', h2]
    have h0sq : Vvec w 0 ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (Vvec w 0)]
    have h1sq : Vvec w 1 ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (Vvec w 1)]
    nlinarith
  nlinarith [norm_nonneg (Vvec w - mk3 0 0 3)]

lemma continuousOn_Vvec : ContinuousOn Vvec halfPlane := by
  intro w hw
  by_cases h0 : w = 0
  · subst h0
    have hV0 : Vvec 0 = mk3 0 0 3 := by
      apply E3_ext <;> simp [Vvec, q0, q1, r2]
    rw [ContinuousWithinAt, hV0, Metric.tendsto_nhds]
    intro ε hε
    let C := 2 * (1 + 6 * Real.pi)
    have hC : 0 < C := by positivity
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (div_pos hε hC))] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [dist_eq_norm]
    calc ‖Vvec z - mk3 0 0 3‖ ≤ C * (‖z‖ / (1 + ‖z‖ ^ 2)) := Vvec_sub_bound z
      _ ≤ C * ‖z‖ := mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg z) (by nlinarith [sq_nonneg ‖z‖])) (le_of_lt hC)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hz hC
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC)
  · have hmem : w ∈ halfPlane \ {0} := ⟨hw, h0⟩
    have hnhds : 𝓝[halfPlane] w = 𝓝[halfPlane \ {0}] w := by
      refine nhdsWithin_eq_iff_eventuallyEq.mpr ?_
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds h0] with z hz
      exact propext ⟨fun h => ⟨h, hz⟩, fun h => h.1⟩
    rw [ContinuousWithinAt, hnhds]
    have hden : ContinuousAt (fun z : E2 => 1 + r2 z) w :=
      continuousAt_const.add continuous_r2.continuousAt
    have hden_ne : 1 + r2 w ≠ 0 := by linarith [r2_nonneg w]
    have hth : ContinuousWithinAt theta (halfPlane \ {0}) w := continuousOn_theta w hmem
    have hc0 : ContinuousWithinAt (fun z => q1 z / (1 + r2 z) - 6 * theta z * q0 z / (1 + r2 z) ^ 2)
        (halfPlane \ {0}) w := by
      refine (continuous_q1.continuousAt.continuousWithinAt.div hden.continuousWithinAt hden_ne).sub ?_
      exact ((continuousWithinAt_const.mul hth).mul continuous_q0.continuousAt.continuousWithinAt).div
        (hden.continuousWithinAt.pow 2) (pow_ne_zero 2 hden_ne)
    have hc1 : ContinuousWithinAt (fun z => -q0 z / (1 + r2 z) - 6 * theta z * q1 z / (1 + r2 z) ^ 2)
        (halfPlane \ {0}) w := by
      refine (continuous_q0.continuousAt.continuousWithinAt.neg.div hden.continuousWithinAt hden_ne).sub ?_
      exact ((continuousWithinAt_const.mul hth).mul continuous_q1.continuousAt.continuousWithinAt).div
        (hden.continuousWithinAt.pow 2) (pow_ne_zero 2 hden_ne)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.comp_continuousWithinAt ?_
    rw [continuousWithinAt_pi]
    intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact continuousWithinAt_const

noncomputable def Nhp (w : E2) : E3 := (‖Vvec w‖)⁻¹ • Vvec w

lemma norm_Nhp (w : E2) : ‖Nhp w‖ = 1 := by
  unfold Nhp
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (Vvec_ne_zero w))),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Vvec_ne_zero w))]

lemma Nhp_zero : Nhp 0 = mk3 0 0 1 := by
  unfold Nhp
  have hV0 : Vvec 0 = mk3 0 0 3 := by apply E3_ext <;> simp [Vvec, q0, q1, r2]
  have hn0 : ‖Vvec 0‖ = 3 := by
    have hsq : ‖Vvec 0‖ ^ 2 = 9 := by rw [hV0, E3_norm_sq]; simp; norm_num
    nlinarith [norm_nonneg (Vvec 0)]
  rw [hn0, hV0]
  apply E3_ext <;> simp

lemma continuousOn_Nhp : ContinuousOn Nhp halfPlane :=
  (continuousOn_Vvec.norm.inv₀ fun w _ => norm_ne_zero_iff.mpr (Vvec_ne_zero w)).smul continuousOn_Vvec

lemma Nhp_sub_e3_bound (w : E2) :
    ‖Nhp w - mk3 0 0 1‖ ≤ (4 / 3) * (1 + 6 * Real.pi) * (‖w‖ / (1 + ‖w‖ ^ 2)) := by
  have hnorm : 3 ≤ ‖Vvec w‖ := Vvec_norm_ge_three w
  have hpos : 0 < ‖Vvec w‖ := by linarith
  have he3 : ‖mk3 0 0 3‖ = 3 := by
    have hsq : ‖mk3 0 0 3‖ ^ 2 = 9 := by rw [E3_norm_sq]; simp; norm_num
    nlinarith [norm_nonneg (mk3 0 0 3)]
  have h1 : mk3 0 0 1 = (3 : ℝ)⁻¹ • mk3 0 0 3 := by apply E3_ext <;> simp
  have hsplit : Nhp w - mk3 0 0 1 =
      (‖Vvec w‖)⁻¹ • (Vvec w - mk3 0 0 3) + ((‖Vvec w‖)⁻¹ - 3⁻¹) • mk3 0 0 3 := by
    unfold Nhp; rw [h1, smul_sub, sub_smul]; abel
  rw [hsplit]
  have hsub := Vvec_sub_bound w
  have hdiff : |(‖Vvec w‖)⁻¹ - (3 : ℝ)⁻¹| = |3 - ‖Vvec w‖| / (‖Vvec w‖ * 3) := by
    have hinv_eq : (‖Vvec w‖)⁻¹ - (3 : ℝ)⁻¹ = (3 - ‖Vvec w‖) / (‖Vvec w‖ * 3) := by
      field_simp
    rw [hinv_eq, abs_div, abs_of_pos (mul_pos hpos (by norm_num))]
  have htri : |3 - ‖Vvec w‖| ≤ ‖Vvec w - mk3 0 0 3‖ := by
    rw [abs_sub_comm]
    simpa [he3] using abs_norm_sub_norm_le (Vvec w) (mk3 0 0 3)
  calc ‖(‖Vvec w‖)⁻¹ • (Vvec w - mk3 0 0 3) + ((‖Vvec w‖)⁻¹ - 3⁻¹) • mk3 0 0 3‖
      ≤ ‖(‖Vvec w‖)⁻¹ • (Vvec w - mk3 0 0 3)‖ + ‖((‖Vvec w‖)⁻¹ - 3⁻¹) • mk3 0 0 3‖ := norm_add_le _ _
    _ = (‖Vvec w‖)⁻¹ * ‖Vvec w - mk3 0 0 3‖ + |(‖Vvec w‖)⁻¹ - 3⁻¹| * 3 := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), Real.norm_eq_abs, he3]
    _ = (‖Vvec w‖)⁻¹ * ‖Vvec w - mk3 0 0 3‖ + |3 - ‖Vvec w‖| / ‖Vvec w‖ := by
        rw [hdiff]; field_simp
    _ ≤ (1 / 3) * ‖Vvec w - mk3 0 0 3‖ + (1 / 3) * ‖Vvec w - mk3 0 0 3‖ := by
        have hinv : (‖Vvec w‖)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) hnorm
        have ha : (‖Vvec w‖)⁻¹ * ‖Vvec w - mk3 0 0 3‖ ≤ (1 / 3) * ‖Vvec w - mk3 0 0 3‖ :=
          mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
        have hb : |3 - ‖Vvec w‖| / ‖Vvec w‖ ≤ (1 / 3) * ‖Vvec w - mk3 0 0 3‖ := by
          rw [div_eq_inv_mul]
          calc (‖Vvec w‖)⁻¹ * |3 - ‖Vvec w‖| ≤ (‖Vvec w‖)⁻¹ * ‖Vvec w - mk3 0 0 3‖ :=
                mul_le_mul_of_nonneg_left htri (by positivity)
            _ ≤ (1 / 3) * ‖Vvec w - mk3 0 0 3‖ := ha
        linarith
    _ = (2 / 3) * ‖Vvec w - mk3 0 0 3‖ := by ring
    _ ≤ (2 / 3) * (2 * (1 + 6 * Real.pi) * (‖w‖ / (1 + ‖w‖ ^ 2))) := by linarith
    _ = (4 / 3) * (1 + 6 * Real.pi) * (‖w‖ / (1 + ‖w‖ ^ 2)) := by ring

noncomputable def Ncl (p : closure Surf) : E3 := Nhp (PhiHomeo.symm p).1

noncomputable def Nsurf (p : Surf) : E3 := Ncl ⟨p.1, subset_closure p.2⟩

lemma continuous_Ncl : Continuous Ncl :=
  (continuousOn_iff_continuous_domRestrict.mp continuousOn_Nhp).comp PhiHomeo.symm.continuous

lemma uniformContinuous_Ncl : UniformContinuous Ncl := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  let C := (4 / 3) * (1 + 6 * Real.pi)
  have hC : 0 < C := by positivity
  let Rw := max 1 (2 * C / ε)
  let R := Rw + Real.pi
  have hRw_pos : 0 < Rw := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_pos : 0 < R := by linarith [Real.pi_pos]
  have hfar : ∀ p : closure Surf, R ≤ ‖p.1‖ → ‖Ncl p - mk3 0 0 1‖ < ε / 2 := by
    intro p hp
    set w := (PhiHomeo.symm p).1
    have hnorm_p : ‖p.1‖ ^ 2 ≤ ‖w‖ ^ 2 + Real.pi ^ 2 := by
      have := norm_Phi_sq_le w
      rwa [Phi_PhiHomeo_symm p] at this
    have hw_ge : Rw ≤ ‖w‖ := by
      have : Rw ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [Real.pi_pos]
      nlinarith [norm_nonneg w]
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hRw_pos hw_ge
    have hfrac : ‖w‖ / (1 + ‖w‖ ^ 2) < 1 / ‖w‖ := by
      rw [div_lt_div_iff₀ (by positivity) hw_pos]
      nlinarith
    have hinv : 1 / ‖w‖ ≤ ε / (2 * C) := by
      rw [div_le_div_iff₀ hw_pos (by positivity)]
      have hge2 : 2 * C / ε ≤ ‖w‖ := le_trans (le_max_right _ _) hw_ge
      have := (div_le_iff₀ hε).mp hge2
      linarith
    calc ‖Ncl p - mk3 0 0 1‖ ≤ C * (‖w‖ / (1 + ‖w‖ ^ 2)) := Nhp_sub_e3_bound w
      _ < C * (1 / ‖w‖) := mul_lt_mul_of_pos_left hfrac hC
      _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hinv (le_of_lt hC)
      _ = ε / 2 := by field_simp
  let K : Set (closure Surf) := {p | ‖p.1‖ ≤ R + 1}
  have hK_comp : IsCompact K := by
    have hemb := isClosed_closure (s := Surf) |>.isClosedEmbedding_subtypeVal
    rw [hemb.isCompact_iff]
    have himg : Subtype.val '' K = closure Surf ∩ closedBall (0 : E3) (R + 1) := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_inter_iff,
        mem_closedBall_zero_iff, K]
      constructor
      · rintro ⟨y, hy, hnorm, rfl⟩; exact ⟨hy, hnorm⟩
      · rintro ⟨hy, hnorm⟩; exact ⟨x, hy, hnorm, rfl⟩
    rw [himg]
    exact (isCompact_closedBall (0 : E3) (R + 1)).inter_left isClosed_closure
  have hucK : UniformContinuousOn Ncl K :=
    hK_comp.uniformContinuousOn_of_continuous continuous_Ncl.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hucK
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hucK ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, ?_⟩
  intro p q hpq
  have hdist : ‖p.1 - q.1‖ < min δ₀ 1 := by simpa [Subtype.dist_eq, dist_eq_norm] using hpq
  have h1 : ‖p.1 - q.1‖ < 1 := lt_of_lt_of_le hdist (min_le_right _ _)
  have hδ : dist p q < δ₀ := lt_of_lt_of_le hpq (min_le_left _ _)
  by_cases hp : ‖p.1‖ ≤ R
  · have hq : ‖q.1‖ ≤ R + 1 := by
      have := norm_sub_norm_le q.1 p.1
      rw [norm_sub_rev] at this
      linarith
    exact hδ₀ p (by change ‖p.1‖ ≤ R + 1; linarith) q hq hδ
  · by_cases hq : ‖q.1‖ ≤ R
    · have hp' : ‖p.1‖ ≤ R + 1 := by
        have := norm_sub_norm_le p.1 q.1
        linarith
      exact hδ₀ p hp' q (by change ‖q.1‖ ≤ R + 1; linarith) hδ
    · rw [dist_eq_norm]
      have hfp := hfar p (le_of_not_ge hp)
      have hfq := hfar q (le_of_not_ge hq)
      calc ‖Ncl p - Ncl q‖ = ‖(Ncl p - mk3 0 0 1) - (Ncl q - mk3 0 0 1)‖ := by abel_nf
        _ ≤ ‖Ncl p - mk3 0 0 1‖ + ‖Ncl q - mk3 0 0 1‖ := norm_sub_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hfp hfq
        _ = ε := add_halves ε

lemma uniformContinuous_Nsurf : UniformContinuous Nsurf := by
  refine uniformContinuous_Ncl.comp ?_
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  exact ⟨ε, hε, fun _ _ h => h⟩

/-! ### Differentiability, Jacobian, and orthogonality of `Phi` on `openHP` -/

lemma hasFDerivAt_div_real {f g : E2 → ℝ} {f' g' : E2 →L[ℝ] ℝ} {x : E2}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun z => f z / g z) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun z => (g z)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt x hg
  have h := hf.mul hinv
  have hfun : (fun z => f z / g z) = fun z => f z * (g z)⁻¹ := funext fun z => div_eq_mul_inv _ _
  rw [hfun]
  refine h.congr_fderiv ?_
  ext d
  simp [smul_eq_mul]
  field_simp [hg0]
  ring

lemma hasFDerivAt_Phi_openHP {w : E2} (hw : w ∈ openHP) :
    let u := w 0
    let v := w 1
    let r := r2 w
    let t := theta w
    let dq0u := (u ^ 4 + 6 * u ^ 2 * v ^ 2 - 3 * v ^ 4) / r ^ 2
    let dq0v := -8 * u ^ 3 * v / r ^ 2
    let dq1u := 8 * u * v ^ 3 / r ^ 2
    let dq1v := (3 * u ^ 4 - 6 * u ^ 2 * v ^ 2 - v ^ 4) / r ^ 2
    let dzu := (2 * u * t) / (1 + r) ^ 2 - v / (1 + r)
    let dzv := (2 * v * t) / (1 + r) ^ 2 + u / (1 + r)
    HasFDerivAt Phi
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun d => mk3 (dq0u * d 0 + dq0v * d 1) (dq1u * d 0 + dq1v * d 1) (dzu * d 0 + dzv * d 1)
           map_add' := fun a b => by apply E3_ext <;> simp <;> ring
           map_smul' := fun c a => by apply E3_ext <;> simp <;> ring } : E2 →ₗ[ℝ] E3)) w := by
  intro u v r t dq0u dq0v dq1u dq1v dzu dzv
  have hv_pos : 0 < v := hw
  have hv_ne : v ≠ 0 := ne_of_gt hv_pos
  have hr_pos : 0 < r := by dsimp [r, r2]; nlinarith [sq_nonneg u]
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have h1r_ne : 1 + r ≠ 0 := by linarith
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp0_ap : ∀ d : E2, p0 d = d 0 := fun _ => rfl
  have hp1_ap : ∀ d : E2, p1 d = d 1 := fun _ => rfl
  have hp0 : HasFDerivAt (fun z : E2 => z 0) p0 w := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun z : E2 => z 1) p1 w := p1.hasFDerivAt
  have hr_fd : HasFDerivAt r2 ((2 * u) • p0 + (2 * v) • p1) w := by
    have h1 := (hp0.pow 2).add (hp1.pow 2)
    refine h1.congr_fderiv ?_
    ext d
    simp [hp0_ap, hp1_ap, smul_eq_mul, u, v]
  have hq0_eq : q0 =ᶠ[𝓝 w] fun z => (z 0 ^ 3 - 3 * z 0 * z 1 ^ 2) / r2 z := by
    filter_upwards [isOpen_openHP.mem_nhds hw] with z hz
    have hzv : 0 < z 1 := hz
    unfold q0; rw [if_neg (ne_of_gt (by unfold r2; nlinarith [sq_nonneg (z 0)] : 0 < r2 z))]
  have hq1_eq : q1 =ᶠ[𝓝 w] fun z => (3 * z 0 ^ 2 * z 1 - z 1 ^ 3) / r2 z := by
    filter_upwards [isOpen_openHP.mem_nhds hw] with z hz
    have hzv : 0 < z 1 := hz
    unfold q1; rw [if_neg (ne_of_gt (by unfold r2; nlinarith [sq_nonneg (z 0)] : 0 < r2 z))]
  have hz_eq : zCoord =ᶠ[𝓝 w] fun z => r2 z / (1 + r2 z) * (Real.pi / 2 - Real.arctan (z 0 / z 1)) := by
    filter_upwards [isOpen_openHP.mem_nhds hw] with z hz
    have hzv : 0 < z 1 := hz
    unfold zCoord theta; rw [if_pos hzv]
  have hq0_fd : HasFDerivAt q0 (dq0u • p0 + dq0v • p1) w := by
    have hnum : HasFDerivAt (fun z : E2 => z 0 ^ 3 - 3 * z 0 * z 1 ^ 2)
        ((3 * u ^ 2 - 3 * v ^ 2) • p0 + (-6 * u * v) • p1) w := by
      have ha := hp0.pow 3
      have hb := ((hp0.const_mul 3).mul (hp1.pow 2))
      refine (ha.sub hb).congr_fderiv ?_
      ext d
      simp [hp0_ap, hp1_ap, smul_eq_mul]
      dsimp [u, v]; ring
    have hdiv := hasFDerivAt_div_real hnum hr_fd hr_ne
    refine (hdiv.congr_of_eventuallyEq hq0_eq).congr_fderiv ?_
    ext d
    simp [hp0_ap, hp1_ap, smul_eq_mul]
    dsimp [dq0u, dq0v, r, r2, u, v] at *
    field_simp; ring
  have hq1_fd : HasFDerivAt q1 (dq1u • p0 + dq1v • p1) w := by
    have hnum : HasFDerivAt (fun z : E2 => 3 * z 0 ^ 2 * z 1 - z 1 ^ 3)
        ((6 * u * v) • p0 + (3 * u ^ 2 - 3 * v ^ 2) • p1) w := by
      have ha := ((hp0.pow 2).const_mul 3).mul hp1
      have hb := hp1.pow 3
      refine (ha.sub hb).congr_fderiv ?_
      ext d
      simp [hp0_ap, hp1_ap, smul_eq_mul]
      dsimp [u, v]; ring
    have hdiv := hasFDerivAt_div_real hnum hr_fd hr_ne
    refine (hdiv.congr_of_eventuallyEq hq1_eq).congr_fderiv ?_
    ext d
    simp [hp0_ap, hp1_ap, smul_eq_mul]
    dsimp [dq1u, dq1v, r, r2, u, v] at *
    field_simp; ring
  have hz_fd : HasFDerivAt zCoord (dzu • p0 + dzv • p1) w := by
    have hfrac : HasFDerivAt (fun z : E2 => r2 z / (1 + r2 z))
        ((2 * u / (1 + r) ^ 2) • p0 + (2 * v / (1 + r) ^ 2) • p1) w := by
      have h1 := hasFDerivAt_div_real hr_fd ((hasFDerivAt_const (1 : ℝ) w).add hr_fd) h1r_ne
      refine h1.congr_fderiv ?_
      ext d
      simp [hp0_ap, hp1_ap, smul_eq_mul]
      dsimp [r, u, v] at *; field_simp; ring
    have hth : HasFDerivAt (fun z : E2 => Real.pi / 2 - Real.arctan (z 0 / z 1))
        ((-v / r) • p0 + (u / r) • p1) w := by
      have hdiv := hasFDerivAt_div_real hp0 hp1 hv_ne
      have harc := (Real.hasDerivAt_arctan (u / v)).comp_hasFDerivAt w hdiv
      have hsub := (hasFDerivAt_const (Real.pi / 2) w).sub harc
      refine hsub.congr_fderiv ?_
      ext d
      simp [hp0_ap, hp1_ap, smul_eq_mul]
      dsimp [r, r2, u, v] at *; field_simp; ring
    have hmul := hfrac.mul hth
    refine (hmul.congr_of_eventuallyEq hz_eq).congr_fderiv ?_
    ext d
    simp [hp0_ap, hp1_ap, smul_eq_mul]
    have ht_eq : Real.pi / 2 - Real.arctan (u / v) = t := (if_pos hv_pos).symm
    rw [ht_eq]
    dsimp [dzu, dzv, r, u, v] at *
    field_simp; ring
  have hpi : HasFDerivAt (fun z : E2 => ![q0 z, q1 z, zCoord z])
      (ContinuousLinearMap.pi ![dq0u • p0 + dq0v • p1, dq1u • p0 + dq1v • p1, dzu • p0 + dzv • p1]) w := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · exact hq0_fd
    · exact hq1_fd
    · exact hz_fd
  have hcomp := toE3CLM.hasFDerivAt.comp w hpi
  change HasFDerivAt Phi _ w at hcomp
  refine hcomp.congr_fderiv ?_
  ext d i
  fin_cases i <;> simp [toE3CLM, hp0_ap, hp1_ap, mk3]

lemma contDiffOn_Phi_openHP : ContDiffOn ℝ 1 Phi openHP := by
  have hp0 : ContDiffOn ℝ 1 (fun z : E2 => z 0) openHP :=
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ 1 (fun z : E2 => z 1) openHP :=
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.contDiffOn
  have hr2 : ContDiffOn ℝ 1 r2 openHP := (hp0.pow 2).add (hp1.pow 2)
  have hrne : ∀ z ∈ openHP, r2 z ≠ 0 := fun z hz => by
    have hzv : 0 < z 1 := hz; exact ne_of_gt (by unfold r2; nlinarith [sq_nonneg (z 0)])
  have h1rne : ∀ z ∈ openHP, 1 + r2 z ≠ 0 := fun z _ => by linarith [r2_nonneg z]
  have hq0 : ContDiffOn ℝ 1 q0 openHP := by
    have hc3 : ContDiffOn ℝ 1 (fun _ : E2 => (3 : ℝ)) openHP := contDiffOn_const
    refine (((hp0.pow 3).sub ((hc3.mul hp0).mul (hp1.pow 2))).div hr2 hrne).congr ?_
    intro z hz; unfold q0; exact if_neg (hrne z hz)
  have hq1 : ContDiffOn ℝ 1 q1 openHP := by
    have hc3 : ContDiffOn ℝ 1 (fun _ : E2 => (3 : ℝ)) openHP := contDiffOn_const
    refine ((((hc3.mul (hp0.pow 2)).mul hp1).sub (hp1.pow 3)).div hr2 hrne).congr ?_
    intro z hz; unfold q1; exact if_neg (hrne z hz)
  have hz : ContDiffOn ℝ 1 zCoord openHP := by
    have hdiv : ContDiffOn ℝ 1 (fun z : E2 => z 0 / z 1) openHP :=
      hp0.div hp1 (fun z hz => ne_of_gt (show 0 < z 1 from hz))
    have harc : ContDiffOn ℝ 1 (fun z : E2 => Real.arctan (z 0 / z 1)) openHP :=
      (Real.contDiff_arctan.of_le le_top).comp_contDiffOn hdiv
    have hfrac : ContDiffOn ℝ 1 (fun z : E2 => r2 z / (1 + r2 z)) openHP := by
      have hc1 : ContDiffOn ℝ 1 (fun _ : E2 => (1 : ℝ)) openHP := contDiffOn_const
      exact hr2.div (hc1.add hr2) h1rne
    have hcp : ContDiffOn ℝ 1 (fun _ : E2 => Real.pi / 2) openHP := contDiffOn_const
    refine (hfrac.mul (hcp.sub harc)).congr ?_
    intro z hz; unfold zCoord theta; rw [if_pos (show 0 < z 1 from hz)]
  have hpi : ContDiffOn ℝ 1 (fun z : E2 => ![q0 z, q1 z, zCoord z]) openHP := by
    rw [contDiffOn_pi]
    intro i; fin_cases i
    · exact hq0
    · exact hq1
    · exact hz
  exact toE3CLM.contDiff.comp_contDiffOn hpi

lemma projXY_fderiv_Phi_det_three {w : E2} (hw : w ∈ openHP) :
    Function.Bijective (projXY.comp (fderiv ℝ Phi w)) := by
  have hfd := (hasFDerivAt_Phi_openHP hw).fderiv
  have hr_ne : r2 w ≠ 0 := ne_of_gt (by unfold r2; have hv : 0 < w 1 := hw; nlinarith [sq_nonneg (w 0)])
  have hinj : Function.Injective (projXY.comp (fderiv ℝ Phi w)) := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    have h0 : (fderiv ℝ Phi w d) 0 = 0 := congrArg (fun p => p 0) hd
    have h1 : (fderiv ℝ Phi w d) 1 = 0 := congrArg (fun p => p 1) hd
    rw [hfd] at h0 h1
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, mk3_0, mk3_1] at h0 h1
    set u := w 0; set v := w 1; set r := r2 w
    set a := (u ^ 4 + 6 * u ^ 2 * v ^ 2 - 3 * v ^ 4) / r ^ 2
    set b := -8 * u ^ 3 * v / r ^ 2
    set c := 8 * u * v ^ 3 / r ^ 2
    set e := (3 * u ^ 4 - 6 * u ^ 2 * v ^ 2 - v ^ 4) / r ^ 2
    have hdet : a * e - b * c = 3 := by
      dsimp [a, b, c, e, r, r2, u, v] at *
      field_simp; ring
    have hd0 : d 0 = 0 := by
      have : (a * e - b * c) * d 0 = e * (a * d 0 + b * d 1) - b * (c * d 0 + e * d 1) := by ring
      rw [hdet, h0, h1] at this; linarith
    have hd1 : d 1 = 0 := by
      have : (a * e - b * c) * d 1 = a * (c * d 0 + e * d 1) - c * (a * d 0 + b * d 1) := by ring
      rw [hdet, h0, h1] at this; linarith
    exact E2_ext hd0 hd1
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (projXY.comp (fderiv ℝ Phi w)).toLinearMap) hinj⟩

lemma fderiv_Phi_injective {w : E2} (hw : w ∈ openHP) : Function.Injective (fderiv ℝ Phi w) :=
  Function.Injective.of_comp (f := projXY) (projXY_fderiv_Phi_det_three hw).1

lemma inner_Vvec_fderiv_Phi {w : E2} (hw : w ∈ openHP) (d : E2) :
    inner ℝ (Vvec w) (fderiv ℝ Phi w d) = 0 := by
  have hfd := (hasFDerivAt_Phi_openHP hw).fderiv
  have hr_ne : r2 w ≠ 0 := ne_of_gt (by unfold r2; have hv : 0 < w 1 := hw; nlinarith [sq_nonneg (w 0)])
  have h1r_ne : 1 + r2 w ≠ 0 := by linarith [r2_nonneg w]
  rw [E3_inner, hfd]
  simp only [Vvec, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    mk3_0, mk3_1, mk3_2]
  have hq0 : q0 w = (w 0 ^ 3 - 3 * w 0 * w 1 ^ 2) / r2 w := if_neg hr_ne
  have hq1 : q1 w = (3 * w 0 ^ 2 * w 1 - w 1 ^ 3) / r2 w := if_neg hr_ne
  rw [hq0, hq1]
  unfold r2 at hr_ne h1r_ne ⊢
  field_simp
  ring

lemma isOpenEmbedding_Phi_openHP :
    Topology.IsOpenEmbedding (fun x : openHP => (⟨Phi x.1, x.1, x.2, rfl⟩ : Surf)) := by
  let e1 : openHP ≃ₜ {w : halfPlane | 0 < w.1 1} :=
    { toFun := fun x => ⟨⟨x.1, openHP_subset_halfPlane x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let e2 : {w : halfPlane | 0 < w.1 1} ≃ₜ Surf :=
    { toFun := fun x => ⟨(PhiHomeo x.1).1, x.1.1, x.2, rfl⟩
      invFun := fun p =>
        ⟨PhiHomeo.symm ⟨p.1, subset_closure p.2⟩, by
          have h := Phi_mem_Surf_iff (PhiHomeo.symm ⟨p.1, subset_closure p.2⟩).2
          rw [Phi_PhiHomeo_symm] at h
          exact h.mp p.2⟩
      left_inv := fun x => by ext; simp
      right_inv := fun p => by ext : 1; exact Phi_PhiHomeo_symm ⟨p.1, subset_closure p.2⟩
      continuous_toFun := (continuous_subtype_val.comp (PhiHomeo.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        Continuous.subtype_mk
          (PhiHomeo.symm.continuous.comp
            (continuous_subtype_val.subtype_mk (fun p : Surf => subset_closure p.2)))
          (fun p => by
            have h := Phi_mem_Surf_iff (PhiHomeo.symm ⟨p.1, subset_closure p.2⟩).2
            rw [Phi_PhiHomeo_symm] at h
            exact h.mp p.2) }
  exact (e1.trans e2).isOpenEmbedding

lemma inner_Nsurf_fderiv_eq_zero {U : Set E2} (hU : IsOpen U) {φ : E2 → E3}
    (hφC1 : ContDiffOn ℝ 1 φ U) (hmem : ∀ x ∈ U, φ x ∈ Surf) {x : E2} (hx : x ∈ U) (v : E2) :
    inner ℝ (Nsurf ⟨φ x, hmem x hx⟩) (fderiv ℝ φ x v) = 0 := by
  let p : Surf := ⟨φ x, hmem x hx⟩
  obtain ⟨w₀, hw₀, hw₀Eq⟩ := p.2
  have hw₀_symm : (PhiHomeo.symm ⟨p.1, subset_closure p.2⟩).1 = w₀ :=
    Phi_injOn_halfPlane (PhiHomeo.symm ⟨p.1, subset_closure p.2⟩).2
      (openHP_subset_halfPlane hw₀) (by rw [Phi_PhiHomeo_symm, hw₀Eq])
  have hstrict_Phi : HasStrictFDerivAt Phi (fderiv ℝ Phi w₀) w₀ :=
    (contDiffOn_Phi_openHP.contDiffAt (isOpen_openHP.mem_nhds hw₀)).hasStrictFDerivAt (by norm_num)
  have hstrict_proj : HasStrictFDerivAt (projXY ∘ Phi) (projXY.comp (fderiv ℝ Phi w₀)) w₀ :=
    projXY.hasStrictFDerivAt.comp w₀ hstrict_Phi
  let L : E2 ≃L[ℝ] E2 :=
    (LinearEquiv.ofBijective (projXY.comp (fderiv ℝ Phi w₀)).toLinearMap
      (projXY_fderiv_Phi_det_three hw₀)).toContinuousLinearEquiv
  have hstrict_L : HasStrictFDerivAt (projXY ∘ Phi) (L : E2 →L[ℝ] E2) w₀ := hstrict_proj
  let g := hstrict_L.localInverse (projXY ∘ Phi) L w₀
  have hg_fd : HasStrictFDerivAt g (L.symm : E2 →L[ℝ] E2) (projXY (Phi w₀)) :=
    hstrict_L.to_localInverse
  have hg_left : ∀ᶠ z in 𝓝 w₀, g (projXY (Phi z)) = z :=
    hstrict_L.eventually_left_inverse
  let h : E2 → E2 := fun y =>
    if hy : y ∈ U then (PhiHomeo.symm ⟨φ y, subset_closure (hmem y hy)⟩).1 else w₀
  have hhx : h x = w₀ := by
    simp only [h, dif_pos hx]
    exact hw₀_symm
  have hh_cont : ContinuousAt h x := by
    have heq : h =ᶠ[𝓝 x] fun y => (PhiHomeo.symm ⟨if hy : y ∈ U then φ y else p.1, by
        split_ifs with hy
        · exact subset_closure (hmem y hy)
        · exact subset_closure p.2⟩).1 := by
      filter_upwards [hU.mem_nhds hx] with y hy
      simp [h, hy]
    have hφ_cont : ContinuousAt φ x := (hφC1.continuousOn.continuousAt (hU.mem_nhds hx))
    have hcont_sub : ContinuousAt (fun y => (⟨if hy : y ∈ U then φ y else p.1, by
        split_ifs with hy
        · exact subset_closure (hmem y hy)
        · exact subset_closure p.2⟩ : closure Surf)) x := by
      rw [ContinuousAt]
      refine tendsto_subtype_rng.mpr ?_
      have hval : (fun y => if hy : y ∈ U then φ y else p.1) =ᶠ[𝓝 x] φ := by
        filter_upwards [hU.mem_nhds hx] with y hy
        simp [hy]
      have hlim : Tendsto (fun y => if hy : y ∈ U then φ y else p.1) (𝓝 x) (𝓝 (φ x)) :=
        hφ_cont.tendsto.congr' hval.symm
      convert hlim using 1
      simp [hx]
    exact (continuous_subtype_val.continuousAt.comp (PhiHomeo.symm.continuous.continuousAt.comp hcont_sub)).congr heq.symm
  have hPhi_h : ∀ᶠ y in 𝓝 x, Phi (h y) = φ y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simp only [h, dif_pos hy]
    exact Phi_PhiHomeo_symm ⟨φ y, subset_closure (hmem y hy)⟩
  have hh_eq_g : h =ᶠ[𝓝 x] fun y => g (projXY (φ y)) := by
    have h1 : ∀ᶠ y in 𝓝 x, g (projXY (Phi (h y))) = h y := by
      rw [← hhx] at hg_left
      exact hh_cont.eventually hg_left
    filter_upwards [h1, hPhi_h] with y hy1 hy2
    rw [← hy1, hy2]
  have hφ_diff : DifferentiableAt ℝ φ x :=
    (hφC1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hg_diff : DifferentiableAt ℝ (fun y => g (projXY (φ y))) x := by
    have hg' : DifferentiableAt ℝ g (projXY (φ x)) := by
      have : φ x = Phi w₀ := hw₀Eq.symm
      rw [this]; exact hg_fd.differentiableAt
    exact hg'.comp x (projXY.differentiableAt.comp x hφ_diff)
  have hh_diff : DifferentiableAt ℝ h x := hg_diff.congr_of_eventuallyEq hh_eq_g
  have hPhi_diff : DifferentiableAt ℝ Phi (h x) := by
    rw [hhx]; exact (hasFDerivAt_Phi_openHP hw₀).differentiableAt
  have hchain : HasFDerivAt φ ((fderiv ℝ Phi w₀).comp (fderiv ℝ h x)) x := by
    have hcomp := (hPhi_diff.hasFDerivAt.comp x hh_diff.hasFDerivAt)
    rw [hhx] at hcomp
    exact hcomp.congr_of_eventuallyEq (hPhi_h.mono fun y hy => hy.symm)
  rw [hchain.fderiv, ContinuousLinearMap.comp_apply]
  change inner ℝ (Nhp (PhiHomeo.symm ⟨p.1, subset_closure p.2⟩).1) _ = 0
  rw [hw₀_symm]
  unfold Nhp
  rw [inner_smul_left, inner_Vvec_fderiv_Phi hw₀, mul_zero]

lemma isC1SurfaceWithNormal_Surf : IsC1SurfaceWithNormal Surf Nsurf := by
  refine ⟨?_, ?_, uniformContinuous_Nsurf, ?_⟩
  · intro p
    refine ⟨openHP, isOpen_openHP, Phi, contDiffOn_Phi_openHP, fun x hx => ⟨x, hx, rfl⟩,
      fun x hx => fderiv_Phi_injective hx, isOpenEmbedding_Phi_openHP, ?_⟩
    obtain ⟨w, hw, hwEq⟩ := p.2
    exact ⟨⟨w, hw⟩, Subtype.ext hwEq⟩
  · intro p
    unfold Nsurf Ncl
    exact norm_Nhp _
  · intro p U hU φ hφC1 hmem _ x hx hφx v
    have hp_eq : p = ⟨φ x, hmem x hx⟩ := Subtype.ext hφx.symm
    rw [hp_eq]
    exact inner_Nsurf_fderiv_eq_zero hU hφC1 hmem hx v

/-! ### Part 4: `¬ IsC1ManifoldWithBoundary Surf` -/

lemma convex_halfPlane : Convex ℝ halfPlane := by
  intro x hx y hy a b ha hb _
  have hx' : 0 ≤ x 1 := hx
  have hy' : 0 ≤ y 1 := hy
  change 0 ≤ (a • x + b • y) 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith

lemma uniqueDiffOn_inter_halfPlane {U : Set E2} (hU : IsOpen U) :
    UniqueDiffOn ℝ (U ∩ halfPlane) := by
  intro x ⟨hxU, hxHP⟩
  have hxHP' : 0 ≤ x 1 := hxHP
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x hxU
  have hconv : Convex ℝ (Metric.ball x r ∩ halfPlane) :=
    (convex_ball x r).inter convex_halfPlane
  have hne : (interior (Metric.ball x r ∩ halfPlane)).Nonempty := by
    refine ⟨mk2 (x 0) (x 1 + r / 2), ?_⟩
    rw [interior_inter, isOpen_ball.interior_eq]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖mk2 (x 0) (x 1 + r / 2) - x‖ ^ 2 = (r / 2) ^ 2 := by
        rw [E2_norm_sq]; simp
      have hn : ‖mk2 (x 0) (x 1 + r / 2) - x‖ = r / 2 := by
        nlinarith [norm_nonneg (mk2 (x 0) (x 1 + r / 2) - x)]
      linarith
    · exact mem_interior.mpr ⟨openHP, openHP_subset_halfPlane, isOpen_openHP, by
        change 0 < x 1 + r / 2; linarith⟩
  have hmem : x ∈ Metric.ball x r ∩ halfPlane := ⟨Metric.mem_ball_self hr_pos, hxHP⟩
  exact (uniqueDiffOn_convex hconv hne x hmem).mono (inter_subset_inter_left _ hr_sub)

lemma fderivWithin_z_zero_at_origin {U : Set E2} (hU : IsOpen U) {ψ : E2 → E3}
    (hψC1 : ContDiffOn ℝ 1 ψ (U ∩ halfPlane))
    (hmem : ∀ x ∈ U ∩ halfPlane, ψ x ∈ closure Surf)
    (hS : ∀ x ∈ U ∩ halfPlane, ψ x ∈ Surf ↔ 0 < x 1)
    {x₀ : E2} (hx₀U : x₀ ∈ U) (hx₀HP : x₀ ∈ halfPlane) (hψx₀ : ψ x₀ = 0) (hx₀1 : x₀ 1 = 0)
    (h0_cl : (0 : E3) ∈ closure Surf) (v : E2) :
    (fderivWithin ℝ ψ (U ∩ halfPlane) x₀ v) 2 = 0 := by
  have hUo : IsOpen (U ∩ openHP) := hU.inter isOpen_openHP
  have hUo_sub : U ∩ openHP ⊆ U ∩ halfPlane := inter_subset_inter_right U openHP_subset_halfPlane
  have hmemS : ∀ z ∈ U ∩ openHP, ψ z ∈ Surf := fun z hz => (hS z (hUo_sub hz)).mpr hz.2
  have hnorm_orth : ∀ x (hx : x ∈ U ∩ openHP),
      inner ℝ (Ncl ⟨ψ x, hmem x (hUo_sub hx)⟩) (fderivWithin ℝ ψ (U ∩ halfPlane) x v) = 0 := by
    intro x hx
    have hfd_eq : fderivWithin ℝ ψ (U ∩ halfPlane) x = fderiv ℝ ψ x :=
      fderivWithin_of_mem_nhds (Filter.mem_of_superset (hUo.mem_nhds hx) hUo_sub)
    rw [hfd_eq]
    exact inner_Nsurf_fderiv_eq_zero hUo (hψC1.mono hUo_sub) hmemS hx v
  let xSeq : ℕ → E2 := fun n => mk2 (x₀ 0) (1 / ((n : ℝ) + 1))
  have hxSeq_lim : Tendsto xSeq atTop (𝓝 x₀) := by
    have hx₀_eq : mk2 (x₀ 0) 0 = x₀ := E2_ext rfl hx₀1.symm
    rw [← hx₀_eq]
    exact continuous_mk2.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat)
  have hxSeq_open : ∀ n, xSeq n ∈ openHP := fun n => by
    change 0 < 1 / ((n : ℝ) + 1); positivity
  have hxSeq_evUo : ∀ᶠ n in atTop, xSeq n ∈ U ∩ openHP :=
    (hxSeq_lim.eventually (hU.mem_nhds hx₀U)).mono fun n hn => ⟨hn, hxSeq_open n⟩
  have hxSeq_evUh : ∀ᶠ n in atTop, xSeq n ∈ U ∩ halfPlane :=
    hxSeq_evUo.mono fun n hn => hUo_sub hn
  have hxSeq_within : Tendsto xSeq atTop (𝓝[U ∩ halfPlane] x₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within xSeq hxSeq_lim hxSeq_evUh
  have hψ_lim : Tendsto (fun n => ψ (xSeq n)) atTop (𝓝 0) := by
    rw [← hψx₀]
    exact (hψC1.continuousOn x₀ ⟨hx₀U, hx₀HP⟩).tendsto.comp hxSeq_within
  let pSeq : ℕ → closure Surf := fun n =>
    ⟨if h : xSeq n ∈ U ∩ halfPlane then ψ (xSeq n) else 0, by
      split_ifs with h
      · exact hmem (xSeq n) h
      · exact h0_cl⟩
  have hN_lim : Tendsto (fun n => Ncl (pSeq n)) atTop (𝓝 (mk3 0 0 1)) := by
    have hN0 : Ncl ⟨0, h0_cl⟩ = mk3 0 0 1 := by
      unfold Ncl
      have h0_symm : (PhiHomeo.symm ⟨0, h0_cl⟩).1 = 0 := by
        have hPhi0 : Phi 0 = 0 := by apply E3_ext <;> simp [Phi, q0, q1, zCoord, r2]
        exact Phi_injOn_halfPlane (PhiHomeo.symm ⟨0, h0_cl⟩).2 (by simp [halfPlane])
          (by rw [Phi_PhiHomeo_symm, hPhi0])
      rw [h0_symm, Nhp_zero]
    rw [← hN0]
    refine continuous_Ncl.continuousAt.tendsto.comp (tendsto_subtype_rng.mpr ?_)
    refine hψ_lim.congr' ?_
    filter_upwards [hxSeq_evUh] with n hn
    simp [pSeq, hn]
  have hfd_lim : Tendsto (fun n => fderivWithin ℝ ψ (U ∩ halfPlane) (xSeq n) v) atTop
      (𝓝 (fderivWithin ℝ ψ (U ∩ halfPlane) x₀ v)) := by
    have hcont := hψC1.continuousOn_fderivWithin (uniqueDiffOn_inter_halfPlane hU) le_rfl
    exact ((ContinuousLinearMap.apply ℝ E3 v).continuous.continuousAt.tendsto).comp
      ((hcont x₀ ⟨hx₀U, hx₀HP⟩).tendsto.comp hxSeq_within)
  have hinner_lim := Tendsto.inner (𝕜 := ℝ) hN_lim hfd_lim
  have hinner_zero : Tendsto (fun n => inner ℝ (Ncl (pSeq n)) (fderivWithin ℝ ψ (U ∩ halfPlane) (xSeq n) v))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hxSeq_evUo] with n hn
    have hnh : xSeq n ∈ U ∩ halfPlane := hUo_sub hn
    have hpEq : pSeq n = ⟨ψ (xSeq n), hmem (xSeq n) hnh⟩ := Subtype.ext (by simp [pSeq, hnh])
    rw [hpEq]
    exact (hnorm_orth (xSeq n) hn).symm
  have h0 := tendsto_nhds_unique hinner_lim hinner_zero
  rw [E3_inner] at h0
  simpa [mk3] using h0

lemma projXY_comp_injOn_ball {U : Set E2} (hU : IsOpen U) {ψ : E2 → E3}
    (hψC1 : ContDiffOn ℝ 1 ψ (U ∩ halfPlane))
    {x₀ : E2} (hx₀U : x₀ ∈ U) (hx₀HP : x₀ ∈ halfPlane)
    (hinj_df : Function.Injective (fderivWithin ℝ ψ (U ∩ halfPlane) x₀))
    (hfd_z_zero : ∀ v : E2, (fderivWithin ℝ ψ (U ∩ halfPlane) x₀ v) 2 = 0) :
    ∃ δ > 0, Metric.ball x₀ δ ⊆ U ∧ InjOn (fun x => projXY (ψ x)) (Metric.ball x₀ δ ∩ halfPlane) := by
  let F : E2 → E2 := fun x => projXY (ψ x)
  let L : E2 →L[ℝ] E2 := projXY.comp (fderivWithin ℝ ψ (U ∩ halfPlane) x₀)
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv0 : (fderivWithin ℝ ψ (U ∩ halfPlane) x₀ v) 0 = 0 := congrArg (fun p => p 0) hv
    have hv1 : (fderivWithin ℝ ψ (U ∩ halfPlane) x₀ v) 1 = 0 := congrArg (fun p => p 1) hv
    have hzero : fderivWithin ℝ ψ (U ∩ halfPlane) x₀ v = 0 := E3_ext hv0 hv1 (hfd_z_zero v)
    exact hinj_df (by rw [hzero, map_zero])
  have hL_lower_ex : ∃ c > 0, ∀ v : E2, c * ‖v‖ ≤ ‖L v‖ := by
    have hcomp : IsCompact (Metric.sphere (0 : E2) 1) := isCompact_sphere (0 : E2) 1
    have hne : (Metric.sphere (0 : E2) 1).Nonempty := by
      refine ⟨mk2 1 0, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖mk2 1 0‖ ^ 2 = 1 := by rw [E2_norm_sq]; simp
      nlinarith [norm_nonneg (mk2 1 0)]
    obtain ⟨v₀, hv₀S, hv₀min⟩ := hcomp.exists_isMinOn hne (L.continuous.norm.continuousOn)
    have hv₀_norm : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv₀S
    have hv₀_ne : v₀ ≠ 0 := by intro h; rw [h, norm_zero] at hv₀_norm; norm_num at hv₀_norm
    have hLv₀_ne : L v₀ ≠ 0 := fun h => hv₀_ne (hL_inj (by rw [h, map_zero]))
    refine ⟨‖L v₀‖, norm_pos_iff.mpr hLv₀_ne, fun v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have huS : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : E2) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ (ne_of_gt hvn)]
      have hmin : ‖L v₀‖ ≤ ‖L (‖v‖⁻¹ • v)‖ := hv₀min huS
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn)] at hmin
      have := mul_le_mul_of_nonneg_right hmin (le_of_lt hvn)
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ (ne_of_gt hvn)] at this
  obtain ⟨c, hc_pos, hL_lower⟩ := hL_lower_ex
  have hF_C1 : ContDiffOn ℝ 1 F (U ∩ halfPlane) := projXY.contDiff.comp_contDiffOn hψC1
  have hF_fd_cont : ContinuousOn (fderivWithin ℝ F (U ∩ halfPlane)) (U ∩ halfPlane) :=
    hF_C1.continuousOn_fderivWithin (uniqueDiffOn_inter_halfPlane hU) le_rfl
  have hF_fd_x₀ : fderivWithin ℝ F (U ∩ halfPlane) x₀ = L :=
    (projXY.hasFDerivAt.comp_hasFDerivWithinAt x₀
      (hψC1.differentiableOn (by norm_num) x₀ ⟨hx₀U, hx₀HP⟩).hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_inter_halfPlane hU x₀ ⟨hx₀U, hx₀HP⟩)
  have hcont_x₀ := hF_fd_cont x₀ ⟨hx₀U, hx₀HP⟩
  rw [ContinuousWithinAt, hF_fd_x₀, Metric.tendsto_nhds] at hcont_x₀
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhdsWithin_iff.mp (hcont_x₀ (c / 2) (half_pos hc_pos))
  let δ := min r₁ r₂
  have hδ_pos : 0 < δ := lt_min hr₁_pos hr₂_pos
  refine ⟨δ, hδ_pos, (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub, ?_⟩
  let K : Set E2 := Metric.ball x₀ δ ∩ halfPlane
  have hK_sub : K ⊆ U ∩ halfPlane := fun x ⟨hxB, hxH⟩ =>
    ⟨hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hxB), hxH⟩
  have hK_conv : Convex ℝ K := (convex_ball x₀ δ).inter convex_halfPlane
  intro a ha b hb hFab
  let G : E2 → E2 := fun x => F x - L x
  let G' : E2 → E2 →L[ℝ] E2 := fun x => fderivWithin ℝ F (U ∩ halfPlane) x - L
  have hG_fd : ∀ x ∈ K, HasFDerivWithinAt G (G' x) K x := fun x hx =>
    (((hF_C1.differentiableOn (by norm_num) x (hK_sub hx)).hasFDerivWithinAt).mono hK_sub).sub
      L.hasFDerivAt.hasFDerivWithinAt
  have hG_norm : ∀ x ∈ K, ‖G' x‖ ≤ c / 2 := fun x hx => by
    have hx2 : x ∈ Metric.ball x₀ r₂ := Metric.ball_subset_ball (min_le_right _ _) hx.1
    exact le_of_lt (by simpa [G', dist_eq_norm] using hr₂ ⟨hx2, hK_sub hx⟩)
  have hMVT : ‖G b - G a‖ ≤ (c / 2) * ‖b - a‖ :=
    hK_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hG_fd hG_norm ha hb
  have hEq : G b - G a = -L (b - a) := by
    have hF : F a = F b := hFab
    dsimp [G]; rw [hF, map_sub]; abel
  rw [hEq, norm_neg] at hMVT
  have hlow := hL_lower (b - a)
  have hle : c * ‖b - a‖ ≤ (c / 2) * ‖b - a‖ := le_trans hlow hMVT
  have hle0 : (c / 2) * ‖b - a‖ ≤ 0 := by linarith
  have hnn : 0 ≤ ‖b - a‖ := norm_nonneg (b - a)
  have hnorm0 : ‖b - a‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖b - a‖ := lt_of_le_of_ne hnn (Ne.symm hne)
    have : 0 < (c / 2) * ‖b - a‖ := mul_pos (half_pos hc_pos) hpos
    linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

lemma Phi_zero : Phi 0 = 0 := by
  apply E3_ext <;> simp [Phi, q0, q1, zCoord, r2]

lemma two_sheets_near_zero {ε : ℝ} (hε_pos : 0 < ε) :
    ∃ w₁ ∈ halfPlane, ∃ w₂ ∈ halfPlane,
      w₁ ≠ w₂ ∧ ‖Phi w₁‖ < ε ∧ ‖Phi w₂‖ < ε ∧ projXY (Phi w₁) = projXY (Phi w₂) := by
  let r := min (ε / 2) (min 1 (ε / (2 * Real.pi)))
  have hr_pos : 0 < r := lt_min (half_pos hε_pos) (lt_min zero_lt_one (div_pos hε_pos (by positivity)))
  let w₁ : E2 := mk2 (r * Real.sqrt 3 / 2) (r / 2)
  let w₂ : E2 := mk2 (-(r * Real.sqrt 3 / 2)) (r / 2)
  have hw₁_hp : w₁ ∈ halfPlane := by change 0 ≤ r / 2; linarith
  have hw₂_hp : w₂ ∈ halfPlane := by change 0 ≤ r / 2; linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr2_w₁ : r2 w₁ = r ^ 2 := by
    unfold r2; simp only [w₁, mk2_0, mk2_1]
    calc (r * Real.sqrt 3 / 2) ^ 2 + (r / 2) ^ 2 = r ^ 2 * (Real.sqrt 3 ^ 2 + 1) / 4 := by ring
      _ = r ^ 2 := by rw [hsq3]; ring
  have hr2_w₂ : r2 w₂ = r ^ 2 := by
    unfold r2; simp only [w₂, mk2_0, mk2_1]
    calc (-(r * Real.sqrt 3 / 2)) ^ 2 + (r / 2) ^ 2 = r ^ 2 * (Real.sqrt 3 ^ 2 + 1) / 4 := by ring
      _ = r ^ 2 := by rw [hsq3]; ring
  have hPhi_norm : ∀ w : E2, r2 w = r ^ 2 → ‖Phi w‖ < ε := by
    intro w hrw
    have hz : |zCoord w| ≤ r ^ 2 * Real.pi := by
      have hnn : 0 ≤ zCoord w := mul_nonneg (div_nonneg (r2_nonneg w) (by linarith [r2_nonneg w])) (theta_nonneg w)
      rw [abs_of_nonneg hnn]
      unfold zCoord
      have hfr : r2 w / (1 + r2 w) ≤ r2 w := div_le_self (r2_nonneg w) (by linarith [r2_nonneg w])
      rw [hrw] at hfr ⊢
      exact mul_le_mul hfr (theta_le_pi w) (theta_nonneg w) (sq_nonneg r)
    have hsq : ‖Phi w‖ ^ 2 ≤ r ^ 2 + (r ^ 2 * Real.pi) ^ 2 := by
      rw [E3_norm_sq]; simp only [Phi, mk3_0, mk3_1, mk3_2]
      rw [q0_sq_add_q1_sq, hrw]
      have : zCoord w ^ 2 ≤ (r ^ 2 * Real.pi) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (zCoord w)]
      linarith
    have hr1 : r ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hr2' : r ≤ ε / 2 := min_le_left _ _
    have hr3 : r ≤ ε / (2 * Real.pi) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hrpi : r ^ 2 * Real.pi ≤ ε / 2 := by
      have h1 : r * Real.pi ≤ ε / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hr3
        linarith
      have hr2_le : r ^ 2 ≤ r := by nlinarith
      calc r ^ 2 * Real.pi ≤ r * Real.pi := mul_le_mul_of_nonneg_right hr2_le (le_of_lt Real.pi_pos)
        _ ≤ ε / 2 := h1
    have hlt : r ^ 2 + (r ^ 2 * Real.pi) ^ 2 < ε ^ 2 := by
      have h1 : r ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith
      have h2 : (r ^ 2 * Real.pi) ^ 2 ≤ (ε / 2) ^ 2 := by
        have hnn : 0 ≤ r ^ 2 * Real.pi := mul_nonneg (sq_nonneg r) (le_of_lt Real.pi_pos)
        nlinarith
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
      linarith
    nlinarith [norm_nonneg (Phi w)]
  have hq0_w₁ : q0 w₁ = 0 := by
    unfold q0; rw [if_neg (by rw [hr2_w₁]; positivity)]
    simp only [w₁, mk2_0, mk2_1]
    have hnum : (r * Real.sqrt 3 / 2) ^ 3 - 3 * (r * Real.sqrt 3 / 2) * (r / 2) ^ 2 = 0 := by
      calc (r * Real.sqrt 3 / 2) ^ 3 - 3 * (r * Real.sqrt 3 / 2) * (r / 2) ^ 2
          = r ^ 3 * Real.sqrt 3 * (Real.sqrt 3 ^ 2 - 3) / 8 := by ring
        _ = 0 := by rw [hsq3]; ring
    rw [hnum, zero_div]
  have hq0_w₂ : q0 w₂ = 0 := by
    unfold q0; rw [if_neg (by rw [hr2_w₂]; positivity)]
    simp only [w₂, mk2_0, mk2_1]
    have hnum : (-(r * Real.sqrt 3 / 2)) ^ 3 - 3 * (-(r * Real.sqrt 3 / 2)) * (r / 2) ^ 2 = 0 := by
      calc (-(r * Real.sqrt 3 / 2)) ^ 3 - 3 * (-(r * Real.sqrt 3 / 2)) * (r / 2) ^ 2
          = -(r ^ 3 * Real.sqrt 3 * (Real.sqrt 3 ^ 2 - 3) / 8) := by ring
        _ = 0 := by rw [hsq3]; ring
    rw [hnum, zero_div]
  have hq1_w₁ : q1 w₁ = r := by
    unfold q1; rw [if_neg (by rw [hr2_w₁]; positivity), hr2_w₁]
    simp only [w₁, mk2_0, mk2_1]
    have hnum : 3 * (r * Real.sqrt 3 / 2) ^ 2 * (r / 2) - (r / 2) ^ 3 = r ^ 3 := by
      calc 3 * (r * Real.sqrt 3 / 2) ^ 2 * (r / 2) - (r / 2) ^ 3
          = r ^ 3 * (3 * Real.sqrt 3 ^ 2 - 1) / 8 := by ring
        _ = r ^ 3 := by rw [hsq3]; ring
    rw [hnum]; field_simp
  have hq1_w₂ : q1 w₂ = r := by
    unfold q1; rw [if_neg (by rw [hr2_w₂]; positivity), hr2_w₂]
    simp only [w₂, mk2_0, mk2_1]
    have hnum : 3 * (-(r * Real.sqrt 3 / 2)) ^ 2 * (r / 2) - (r / 2) ^ 3 = r ^ 3 := by
      calc 3 * (-(r * Real.sqrt 3 / 2)) ^ 2 * (r / 2) - (r / 2) ^ 3
          = r ^ 3 * (3 * Real.sqrt 3 ^ 2 - 1) / 8 := by ring
        _ = r ^ 3 := by rw [hsq3]; ring
    rw [hnum]; field_simp
  have hne : w₁ ≠ w₂ := by
    intro h
    have h0_eq := congrArg (fun p : E2 => p 0) h
    simp only [w₁, w₂, mk2_0] at h0_eq
    have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  refine ⟨w₁, hw₁_hp, w₂, hw₂_hp, hne, hPhi_norm w₁ hr2_w₁, hPhi_norm w₂ hr2_w₂, ?_⟩
  apply E2_ext
  · simp [Phi, hq0_w₁, hq0_w₂]
  · simp [Phi, hq1_w₁, hq1_w₂]

lemma not_isC1ManifoldWithBoundary_Surf : ¬ IsC1ManifoldWithBoundary Surf := by
  intro hM
  have h0_cl : (0 : E3) ∈ closure Surf := by
    rw [← Phi_zero]; exact Phi_mem_closure_Surf (by simp [halfPlane])
  obtain ⟨U, hU, ψ, hψC1, hmem, hinj_df, hemb, hS, ⟨⟨x₀, hx₀U, hx₀HP⟩, hx₀Eq⟩⟩ :=
    hM ⟨0, h0_cl⟩
  have hψx₀ : ψ x₀ = 0 := congrArg Subtype.val hx₀Eq
  have hx₀_notS : ψ x₀ ∉ Surf := by
    rw [hψx₀, ← Phi_zero, Phi_mem_Surf_iff (by simp [halfPlane])]
    simp
  have hx₀1 : x₀ 1 = 0 := le_antisymm (not_lt.mp (mt (hS x₀ ⟨hx₀U, hx₀HP⟩).mpr hx₀_notS)) hx₀HP
  have hfd_z_zero : ∀ v : E2, (fderivWithin ℝ ψ (U ∩ halfPlane) x₀ v) 2 = 0 :=
    fderivWithin_z_zero_at_origin hU hψC1 hmem hS hx₀U hx₀HP hψx₀ hx₀1 h0_cl
  obtain ⟨δ, hδ_pos, _, hF_inj_K⟩ :=
    projXY_comp_injOn_ball hU hψC1 hx₀U hx₀HP (hinj_df x₀ ⟨hx₀U, hx₀HP⟩) hfd_z_zero
  let ψcl : ↥(U ∩ halfPlane) → closure Surf := fun x => ⟨ψ x.1, hmem x.1 x.2⟩
  let Ksub : Set ↥(U ∩ halfPlane) := {x | x.1 ∈ Metric.ball x₀ δ}
  have hImg_open : IsOpen (ψcl '' Ksub) :=
    hemb.isOpenMap Ksub (isOpen_ball.preimage continuous_subtype_val)
  have h0_in_Img : (⟨0, h0_cl⟩ : closure Surf) ∈ ψcl '' Ksub :=
    ⟨⟨x₀, hx₀U, hx₀HP⟩, show x₀ ∈ Metric.ball x₀ δ from Metric.mem_ball_self hδ_pos, hx₀Eq⟩
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hImg_open ⟨0, h0_cl⟩ h0_in_Img
  obtain ⟨w₁, hw₁_hp, w₂, hw₂_hp, hne, hnorm₁, hnorm₂, hprojEq⟩ := two_sheets_near_zero hε_pos
  have hp₁_mem : (⟨Phi w₁, Phi_mem_closure_Surf hw₁_hp⟩ : closure Surf) ∈ ψcl '' Ksub :=
    hε_sub (Metric.mem_ball.mpr (by rw [Subtype.dist_eq, dist_zero_right]; exact hnorm₁))
  have hp₂_mem : (⟨Phi w₂, Phi_mem_closure_Surf hw₂_hp⟩ : closure Surf) ∈ ψcl '' Ksub :=
    hε_sub (Metric.mem_ball.mpr (by rw [Subtype.dist_eq, dist_zero_right]; exact hnorm₂))
  obtain ⟨⟨a, _, haHP⟩, haB, haEq⟩ := hp₁_mem
  obtain ⟨⟨b, _, hbHP⟩, hbB, hbEq⟩ := hp₂_mem
  have hψa : ψ a = Phi w₁ := congrArg Subtype.val haEq
  have hψb : ψ b = Phi w₂ := congrArg Subtype.val hbEq
  have hFab : projXY (ψ a) = projXY (ψ b) := by rw [hψa, hψb]; exact hprojEq
  have hab : a = b := hF_inj_K ⟨haB, haHP⟩ ⟨hbB, hbHP⟩ hFab
  have hPhi_eq : Phi w₁ = Phi w₂ := by rw [← hψa, ← hψb, hab]
  exact hne (Phi_injOn_halfPlane hw₁_hp hw₂_hp hPhi_eq)

end OMA.P_mo_464387

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464387.main) := by
  intro hmain
  exact OMA.P_mo_464387.not_isC1ManifoldWithBoundary_Surf
    (hmain OMA.P_mo_464387.Surf OMA.P_mo_464387.Nsurf
      OMA.P_mo_464387.Surf_nonempty
      OMA.P_mo_464387.boundary_nonempty
      OMA.P_mo_464387.isC1SurfaceWithNormal_Surf
      OMA.P_mo_464387.isC0SurfaceWithBoundary_Surf
      OMA.P_mo_464387.isC1Curve_boundary)
