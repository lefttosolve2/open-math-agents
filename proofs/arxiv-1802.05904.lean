import OMAStatements.S_arxiv_1802_05904

open MeasureTheory Set Metric

namespace OMA.S_arxiv_1802_05904

lemma cs_interval (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) (hab : a ≤ b) :
    (∫ x in a..b, g x) ^ 2 ≤ (b - a) * ∫ x in a..b, g x ^ 2 := by
  have key : ∀ l : ℝ, 0 ≤ (∫ x in a..b, g x ^ 2) - 2 * l * (∫ x in a..b, g x) + l ^ 2 * (b - a) := by
    intro l
    have h1 : 0 ≤ ∫ x in a..b, (g x - l) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
    have h2 : (fun x => (g x - l) ^ 2) = fun x => (g x ^ 2 - (2 * l) * g x) + l ^ 2 := by
      funext x; ring
    rw [h2, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at h1
    · simp at h1; linarith
    all_goals first
      | exact (hg.pow 2).intervalIntegrable _ _
      | exact (continuous_const.mul hg).intervalIntegrable _ _
      | exact ((hg.pow 2).sub (continuous_const.mul hg)).intervalIntegrable _ _
      | exact continuous_const.intervalIntegrable _ _
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  · have hL : 0 < b - a := by linarith
    have := key ((∫ x in a..b, g x) / (b - a))
    have e : (∫ x in a..b, g x ^ 2) - 2 * ((∫ x in a..b, g x) / (b - a)) * (∫ x in a..b, g x)
        + ((∫ x in a..b, g x) / (b - a)) ^ 2 * (b - a)
        = ((b - a) * (∫ x in a..b, g x ^ 2) - (∫ x in a..b, g x) ^ 2) / (b - a) := by
      field_simp; ring
    rw [e] at this
    have := (div_nonneg_iff.mp this)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

lemma poincare (f F : ℝ → ℝ) (τ : ℝ) (hτ : 0 < τ) (hτπ : τ ≤ Real.pi) (hF : ContDiff ℝ 1 F)
    (hF0 : F (-τ) = 0)
    (h1 : ∀ t ∈ Icc (-τ) τ, f t = F t) (h2 : ∀ t ∈ Icc (-Real.pi) Real.pi, t ∉ Icc (-τ) τ → f t = 0)
    (hd1 : ∀ t ∈ Ioo (-τ) τ, deriv f t = deriv F t)
    (hd2 : ∀ t ∈ Icc (-Real.pi) Real.pi, t ∉ Icc (-τ) τ → deriv f t = 0)
    (hpos : ∀ t ∈ Ioo (-τ) τ, 0 < F t) :
    l2Sq f ≤ 4 * τ ^ 2 * l2Sq (deriv f) ∧ 0 < l2Sq f := by
  have hgc : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hsub : Icc (-τ) τ ⊆ Icc (-Real.pi) Real.pi := Icc_subset_Icc (by linarith) hτπ
  have hle : -τ ≤ τ := by linarith
  have eP : l2Sq f = ∫ t in (-τ)..τ, F t ^ 2 := by
    unfold l2Sq
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsub
      (fun x hx => by rw [h2 x hx.1 hx.2]; simp)]
    rw [setIntegral_congr_fun measurableSet_Icc (fun t ht => by rw [h1 t ht]),
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hle]
  have eM : l2Sq (deriv f) = ∫ t in (-τ)..τ, deriv F t ^ 2 := by
    unfold l2Sq
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsub
      (fun x hx => by rw [hd2 x hx.1 hx.2]; simp)]
    rw [integral_Icc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (fun t ht => by rw [hd1 t ht]),
      ← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hle]
  set M := ∫ t in (-τ)..τ, deriv F t ^ 2 with hM
  have hM0 : 0 ≤ M := intervalIntegral.integral_nonneg hle (fun x _ => sq_nonneg _)
  have bound : ∀ t ∈ Icc (-τ) τ, F t ^ 2 ≤ 2 * τ * M := by
    intro t ht
    have eF : F t = ∫ x in (-τ)..t, deriv F x := by
      rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hFd x) (hgc.intervalIntegrable _ _), hF0]; ring
    have hcs := cs_interval (deriv F) hgc (-τ) t ht.1
    have hmono : (∫ x in (-τ)..t, deriv F x ^ 2) ≤ M :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall (fun x => sq_nonneg _)) ((hgc.pow 2).intervalIntegrable _ _)
    have hI0 : 0 ≤ ∫ x in (-τ)..t, deriv F x ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 (fun x _ => sq_nonneg _)
    rw [eF]
    have : t - -τ ≤ 2 * τ := by linarith [ht.2]
    have h0 : 0 ≤ t - -τ := by linarith [ht.1]
    calc _ ≤ (t - -τ) * ∫ x in (-τ)..t, deriv F x ^ 2 := hcs
      _ ≤ (2 * τ) * M := mul_le_mul this hmono hI0 (by linarith)
  constructor
  · rw [eP, eM]
    have := intervalIntegral.integral_mono_on hle ((hF.continuous.pow 2).intervalIntegrable (μ := volume) _ _)
      (continuous_const.intervalIntegrable (μ := volume) _ _) bound
    rw [intervalIntegral.integral_const] at this
    simp only [smul_eq_mul, Pi.pow_apply] at this
    nlinarith
  · rw [eP]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hF.continuous.pow 2).intervalIntegrable _ _) (fun t ht => by have := hpos t ht; positivity)
      (by linarith)

lemma build (z : Plane) (hz : z ∈ disk) (hz0 : z ≠ 0) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/2) :
    ∃ X : Finset Plane, (↑X : Set Plane) ⊆ disk ∧ z ∈ X ∧ ρ / 2 ≤ fill X ∧ fill X ≤ ρ ∧
      separated X (fill X) := by
  classical
  set R : Set Plane := disk \ ball z ρ with hR
  have hRd : R ⊆ disk := sdiff_subset
  obtain ⟨t, -, htf, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0:Plane) 2) (half_pos hρ)
  set N := htf.toFinset.card
  have hbound : ∀ S : Finset Plane, (↑S : Set Plane) ⊆ disk →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ρ ≤ dist u v) → S.card ≤ N := by
    intro S hS hsep
    have hex : ∀ x ∈ S, ∃ y ∈ t, x ∈ ball y (ρ / 2) := by
      intro x hx
      have : x ∈ closedBall (0:Plane) 2 := ball_subset_closedBall (hS hx)
      simpa using hcov this
    let φ : Plane → Plane := fun x => if h : ∃ y ∈ t, x ∈ ball y (ρ / 2) then h.choose else 0
    have hφ : ∀ x ∈ S, φ x ∈ t ∧ x ∈ ball (φ x) (ρ / 2) := by
      intro x hx
      have h := hex x hx
      simp only [φ, dif_pos h]
      exact h.choose_spec
    apply Finset.card_le_card_of_injOn φ
    · intro x hx
      simpa using (hφ x hx).1
    · intro u hu v hv huv
      by_contra hne
      have h1 := (hφ u hu).2
      have h2 := (hφ v hv).2
      rw [mem_ball] at h1 h2
      have := hsep u hu v hv hne
      rw [huv] at h1
      have := dist_triangle_right u v (φ v)
      linarith
  let P : ℕ → Prop := fun k => ∃ S : Finset Plane, (↑S : Set Plane) ⊆ R ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ρ ≤ dist u v) ∧ S.card = k
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  have hm : P (Nat.findGreatest P N) := Nat.findGreatest_spec (Nat.zero_le _) hP0
  obtain ⟨S, hSR, hSsep, hScard⟩ := hm
  have hmax : ∀ y ∈ R, ∃ x ∈ S, dist y x < ρ := by
    intro y hy
    by_contra hcon
    push Not at hcon
    have hyS : y ∉ S := by
      intro h; have := hcon y h; simp at this; linarith
    have hP : P (Nat.findGreatest P N + 1) := by
      refine ⟨insert y S, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hy
        · exact hSR hx
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu' <;>
          rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact absurd rfl huv
        · exact hcon v hv'
        · rw [dist_comm]; exact hcon u hu'
        · exact hSsep u hu' v hv' huv
      · rw [Finset.card_insert_of_notMem hyS, hScard]
    have hle : Nat.findGreatest P N + 1 ≤ N := by
      obtain ⟨S', h1, h2, h3⟩ := hP
      rw [← h3]; exact hbound S' (h1.trans hRd) h2
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle hP
  set X := insert z S with hX
  have hzX : z ∈ X := Finset.mem_insert_self _ _
  have hXne : (↑X : Set Plane).Nonempty := ⟨z, hzX⟩
  have cover : ∀ y ∈ disk, infDist y (↑X : Set Plane) ≤ ρ := by
    intro y hy
    by_cases hyb : y ∈ ball z ρ
    · exact (infDist_le_dist_of_mem hzX).trans (le_of_lt (mem_ball.mp hyb))
    · obtain ⟨x, hxS, hx⟩ := hmax y ⟨hy, hyb⟩
      exact (infDist_le_dist_of_mem (Finset.mem_insert_of_mem hxS : x ∈ X)).trans hx.le
  have hbdd : BddAbove ((fun y : Plane => infDist y (↑X : Set Plane)) '' disk) := by
    refine ⟨ρ, ?_⟩
    rintro _ ⟨y, hy, rfl⟩; exact cover y hy
  have hfle : fill X ≤ ρ := by
    unfold fill
    apply csSup_le (Set.Nonempty.image _ ⟨(0:Plane), by simp [disk]⟩)
    rintro _ ⟨y, hy, rfl⟩; exact cover y hy
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz2 : ‖z‖ < 2 := by simpa [disk] using hz
  set y0 : Plane := (1 - (ρ / 2) / ‖z‖) • z with hy0
  have hy0d : y0 ∈ disk := by
    simp only [disk, mem_ball_zero_iff, hy0, norm_smul, Real.norm_eq_abs]
    have : |1 - ρ / 2 / ‖z‖| * ‖z‖ = |‖z‖ - ρ / 2| := by
      rw [← abs_of_pos hzn, ← abs_mul, abs_of_pos hzn]; congr 1; field_simp
    rw [this, abs_lt]; constructor <;> linarith
  have hy0z : dist y0 z = ρ / 2 := by
    rw [dist_eq_norm, hy0, sub_smul, one_smul, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hfge : ρ / 2 ≤ fill X := by
    have h1 : infDist y0 (↑X : Set Plane) ≤ fill X := le_csSup hbdd ⟨y0, hy0d, rfl⟩
    refine le_trans ?_ h1
    rw [le_infDist hXne]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [hy0z]
    · have hxR := hSR hx
      have : ρ ≤ dist x z := by
        have := hxR.2; rw [mem_ball, not_lt] at this; exact this
      have := dist_triangle x y0 z
      have := dist_comm y0 x
      linarith
  refine ⟨X, ?_, hzX, hfge, hfle, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hz
    · exact hRd (hSR hx)
  · intro u hu v hv huv
    refine hfle.trans ?_
    have aux : ∀ x ∈ S, ρ ≤ dist x z := by
      intro x hx
      have := (hSR hx).2; rw [mem_ball, not_lt] at this; exact this
    rcases Finset.mem_insert.mp hu with rfl | hu' <;>
      rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact absurd rfl huv
    · rw [dist_comm]; exact aux v hv'
    · exact aux u hu'
    · exact hSsep u hu' v hv' huv

lemma trace_poincare (a τ : ℝ) (ha : 0 < a) (ha2 : a < 2) (hτ : 0 < τ) (hτπ : τ ≤ Real.pi)
    (hrel : a ^ 2 + 3 = 4 * a * Real.cos τ) :
    l2Sq (fun t => kernel (Real.sqrt (4 - 4 * a * Real.cos t + a ^ 2))) ≤
      4 * τ ^ 2 * l2Sq (deriv (fun t => kernel (Real.sqrt (4 - 4 * a * Real.cos t + a ^ 2)))) ∧
    0 < l2Sq (fun t => kernel (Real.sqrt (4 - 4 * a * Real.cos t + a ^ 2))) := by
  set Q : ℝ → ℝ := fun t => 4 - 4 * a * Real.cos t + a ^ 2 with hQ
  have hQpos : ∀ t, 0 < Q t := by
    intro t
    have := Real.cos_le_one t
    simp only [hQ]; nlinarith
  have hQ1 : ∀ t, Q t - 1 = 4 * a * (Real.cos τ - Real.cos t) := by
    intro t; simp only [hQ]; linarith
  set F : ℝ → ℝ := fun t => (1 - Real.sqrt (Q t)) ^ 8 *
    (32 * Real.sqrt (Q t) ^ 3 + 25 * Real.sqrt (Q t) ^ 2 + 8 * Real.sqrt (Q t) + 1) with hF
  have hQc : ContDiff ℝ 1 Q := by simp only [hQ]; fun_prop
  have hsc : ContDiff ℝ 1 (fun t => Real.sqrt (Q t)) := hQc.sqrt (fun t => (hQpos t).ne')
  have hFc : ContDiff ℝ 1 F := by
    simp only [hF]
    exact ((contDiff_const.sub hsc).pow 8).mul
      ((((contDiff_const.mul (hsc.pow 3)).add (contDiff_const.mul (hsc.pow 2))).add
        (contDiff_const.mul hsc)).add contDiff_const)
  have kerF : ∀ t, Real.cos τ ≤ Real.cos t → kernel (Real.sqrt (Q t)) = F t := by
    intro t ht
    have hle : Real.sqrt (Q t) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith [hQ1 t]
    simp only [kernel, hF]
    rw [max_eq_left (by linarith)]
  have ker0 : ∀ t, Real.cos t < Real.cos τ → kernel (Real.sqrt (Q t)) = 0 := by
    intro t ht
    have hlt : 1 < Real.sqrt (Q t) := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith [hQ1 t]
    simp only [kernel]
    rw [max_eq_right (by linarith)]; simp
  have cos_in : ∀ t, |t| ≤ τ → Real.cos τ ≤ Real.cos t := by
    intro t ht
    rw [← Real.cos_abs t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) hτπ ht
  have cos_out : ∀ t, τ < |t| → |t| ≤ Real.pi → Real.cos t < Real.cos τ := by
    intro t ht ht'
    rw [← Real.cos_abs t]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hτ.le ht' ht
  have cos_strict : ∀ t, |t| < τ → Real.cos τ < Real.cos t := by
    intro t ht
    rw [← Real.cos_abs t]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t) hτπ ht
  have hpi : 0 < Real.pi := Real.pi_pos
  apply poincare _ F τ hτ hτπ hFc
  · simp only [hF]
    have : Q (-τ) = 1 := by simp only [hQ, Real.cos_neg]; linarith
    rw [this]; simp
  · intro t ht
    exact kerF t (cos_in t (abs_le.mpr ⟨ht.1, ht.2⟩))
  · intro t ht hn
    apply ker0
    apply cos_out t
    · by_contra h; push Not at h; exact hn (abs_le.mp h)
    · exact abs_le.mpr ⟨ht.1, ht.2⟩
  · intro t ht
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact kerF s (cos_in s (abs_le.mpr ⟨hs.1.le, hs.2.le⟩))
  · intro t ht hn
    have hct : Real.cos t < Real.cos τ := by
      apply cos_out t
      · by_contra h; push Not at h; exact hn (abs_le.mp h)
      · exact abs_le.mpr ⟨ht.1, ht.2⟩
    have hev : (fun t => kernel (Real.sqrt (4 - 4 * a * Real.cos t + a ^ 2))) =ᶠ[nhds t]
        (fun _ => (0:ℝ)) := by
      have hopen : IsOpen {s : ℝ | Real.cos s < Real.cos τ} :=
        isOpen_lt Real.continuous_cos continuous_const
      filter_upwards [hopen.mem_nhds hct] with s hs
      exact ker0 s hs
    rw [hev.deriv_eq]; simp
  · intro t ht
    have hc := cos_strict t (abs_lt.mpr ⟨ht.1, ht.2⟩)
    have hlt : Real.sqrt (Q t) < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]; nlinarith [hQ1 t]
    have h0 := Real.sqrt_nonneg (Q t)
    simp only [hF]
    have : 0 < 1 - Real.sqrt (Q t) := by linarith
    positivity

lemma dist_circle (a t : ℝ) : dist (circle t) ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, 0]) =
    Real.sqrt (4 - 4 * a * Real.cos t + a ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp [circle, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  nlinarith [Real.sin_sq_add_cos_sq t]

lemma norm_z (a : ℝ) : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, 0]‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

end OMA.S_arxiv_1802_05904

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1802_05904.main) := by
  open OMA.S_arxiv_1802_05904 in
  intro h
  obtain ⟨A, h0, hA, hh0, H⟩ := h
  set ρ := min h0 (1/2) with hρdef
  have hρ : 0 < ρ := lt_min hh0 (by norm_num)
  have hρ1 : ρ ≤ 1/2 := min_le_right _ _
  have hρh : ρ ≤ h0 := min_le_left _ _
  set B := A * (2 / ρ) ^ 3 with hBdef
  have hB : 0 ≤ B := by positivity
  set τ := min (1/2 : ℝ) (1 / (2 * (B + 1))) with hτdef
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ1 : τ ≤ 1/2 := min_le_left _ _
  have hτB : τ ≤ 1 / (2 * (B + 1)) := min_le_right _ _
  set κ := Real.cos τ with hκdef
  have hκ : 7/8 ≤ κ := by
    have := Real.one_sub_sq_div_two_le_cos (x := τ); nlinarith
  have hκ1 : κ ≤ 1 := Real.cos_le_one τ
  set s := Real.sqrt (4 * κ ^ 2 - 3) with hsdef
  have hs2 : s ^ 2 = 4 * κ ^ 2 - 3 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  set a := 2 * κ - s with hadef
  have ha : 0 < a := by nlinarith
  have ha2 : a < 2 := by linarith
  have hrel : a ^ 2 + 3 = 4 * a * Real.cos τ := by
    rw [← hκdef, hadef]; nlinarith
  set z : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, 0] with hzdef
  have hzn : ‖z‖ = a := by rw [hzdef, norm_z, abs_of_pos ha]
  have hz : z ∈ disk := by simp only [disk, mem_ball_zero_iff, hzn]; exact ha2
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hzn; linarith
  obtain ⟨X, hXd, hzX, hge, hle, hsep⟩ := build z hz hz0 ρ hρ hρ1
  have hfpos : 0 < fill X := by linarith
  have key := H X hXd hfpos (hle.trans hρh) hsep (fun x => if x = z then 1 else 0)
  have htr : boundaryTrace X (fun x => if x = z then 1 else 0) =
      fun t => kernel (Real.sqrt (4 - 4 * a * Real.cos t + a ^ 2)) := by
    funext t
    simp only [boundaryTrace, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' X z, if_pos hzX, traceCenter, hzdef, dist_circle]
  rw [htr] at key
  obtain ⟨hp1, hp2⟩ := trace_poincare a τ ha ha2 hτ (by linarith [Real.pi_gt_three]) hrel
  set f := fun t => kernel (Real.sqrt (4 - 4 * a * Real.cos t + a ^ 2)) with hf
  have hh32 : l2Sq f + l2Sq (deriv f) ≤ h32Sq f := by
    unfold h32Sq
    have : 0 ≤ ∫ t in Icc (-Real.pi) Real.pi, ∫ u in Icc (-Real.pi) Real.pi,
      (deriv f t - deriv f u) ^ 2 / (min |t - u| (2 * Real.pi - |t - u|)) ^ 2 :=
      integral_nonneg (fun t => integral_nonneg (fun u => by positivity))
    linarith
  have hinv : (fill X)⁻¹ ≤ 2 / ρ := by
    have := inv_anti₀ (by positivity : (0:ℝ) < ρ / 2) hge
    rwa [inv_div] at this
  have hinv3 : (fill X)⁻¹ ^ 3 ≤ (2 / ρ) ^ 3 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hfpos.le) hinv 3
  have hAB : A * (fill X)⁻¹ ^ 3 * l2Sq f ≤ B * l2Sq f := by
    apply mul_le_mul_of_nonneg_right _ hp2.le
    rw [hBdef]; exact mul_le_mul_of_nonneg_left hinv3 hA.le
  have h2τ : 2 * τ * (B + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hτB (by positivity : (0:ℝ) ≤ 2 * (B + 1))
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  have h4 : 4 * τ ^ 2 * (B + 1) ≤ 1 := by nlinarith
  have hL' : 0 ≤ l2Sq (deriv f) := by
    unfold l2Sq; exact integral_nonneg (fun t => sq_nonneg _)
  have : (B + 1) * l2Sq f ≤ l2Sq (deriv f) := by nlinarith
  nlinarith
