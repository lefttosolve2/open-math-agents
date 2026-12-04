import OMAStatements.S_mo_126897
import Mathlib

namespace OMA.MO126897

open Set Filter Topology

/-- The hedgehog with countably many spines `[0, ∞)` glued at `0`; the origin is `(0, 0)`. -/
def H : Type := {p : ℕ × ℝ // 0 ≤ p.2 ∧ (p.2 = 0 → p.1 = 0)}

def idx (p : H) : ℕ := p.1.1
def rad (p : H) : ℝ := p.1.2
lemma rad_nonneg (p : H) : 0 ≤ rad p := p.2.1
lemma idx_of_rad (p : H) (h : rad p = 0) : idx p = 0 := p.2.2 h
lemma H_ext (p q : H) (h1 : idx p = idx q) (h2 : rad p = rad q) : p = q :=
  Subtype.ext (Prod.ext h1 h2)

noncomputable def hd (p q : H) : ℝ := if idx p = idx q then |rad p - rad q| else rad p + rad q

noncomputable instance instH : MetricSpace H where
  dist := hd
  dist_self p := by simp [hd]
  dist_comm p q := by
    unfold hd
    by_cases h : idx p = idx q
    · rw [if_pos h, if_pos h.symm, abs_sub_comm]
    · rw [if_neg h, if_neg (Ne.symm h), add_comm]
  dist_triangle p q r := by
    have hp := rad_nonneg p
    have hq := rad_nonneg q
    have hr := rad_nonneg r
    have a1 := le_abs_self (rad p - rad q)
    have a2 := neg_abs_le (rad p - rad q)
    have a3 := le_abs_self (rad q - rad r)
    have a4 := neg_abs_le (rad q - rad r)
    unfold hd
    split_ifs <;>
    first
      | (rw [abs_le]; constructor <;> linarith)
      | linarith
      | (exfalso; omega)
  eq_of_dist_eq_zero := by
    intro p q h
    change hd p q = 0 at h
    unfold hd at h
    by_cases hi : idx p = idx q
    · rw [if_pos hi] at h
      exact H_ext p q hi (by linarith [abs_eq_zero.mp h])
    · rw [if_neg hi] at h
      have hp := rad_nonneg p
      have hq := rad_nonneg q
      exact absurd ((idx_of_rad p (by linarith)).trans (idx_of_rad q (by linarith)).symm) hi

lemma dist_def (p q : H) :
    dist p q = if idx p = idx q then |rad p - rad q| else rad p + rad q := rfl

def o : H := ⟨(0, 0), le_refl _, fun _ => rfl⟩
lemma rad_o : rad o = 0 := rfl
lemma idx_o : idx o = 0 := rfl

lemma dist_o_right (p : H) : dist p o = rad p := by
  rw [dist_def]
  split_ifs <;> simp [rad_o, abs_of_nonneg (rad_nonneg p)]

lemma dist_o_left (p : H) : dist o p = rad p := by rw [dist_comm, dist_o_right]

lemma lipschitz_rad : LipschitzWith 1 rad := by
  apply LipschitzWith.mk_one
  intro p q
  rw [Real.dist_eq, dist_def]
  have a1 := le_abs_self (rad p - rad q)
  have hp := rad_nonneg p
  have hq := rad_nonneg q
  split_ifs
  · exact le_rfl
  · rw [abs_le]; constructor <;> linarith

/-- signed height along spine `i` -/
noncomputable def ht (i : ℕ) (p : H) : ℝ := if idx p = i then rad p else -rad p

lemma continuous_ht (i : ℕ) : Continuous (ht i) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.mk_one
  intro p q
  rw [Real.dist_eq, dist_def]
  have a1 := le_abs_self (rad p - rad q)
  have a2 := neg_abs_le (rad p - rad q)
  have hp := rad_nonneg p
  have hq := rad_nonneg q
  unfold ht
  split_ifs <;>
  first
    | (rw [abs_le]; constructor <;> linarith)
    | (exfalso; omega)

def mk (i : ℕ) (u : ℝ) (hu : 0 < u) : H := ⟨(i, u), hu.le, fun h => absurd h hu.ne'⟩

noncomputable def gam (i : ℕ) (u : ℝ) : H :=
  if hu : 0 < u then mk i u hu else o

lemma gam_nonpos (i : ℕ) {u : ℝ} (hu : ¬ 0 < u) : gam i u = o := dif_neg hu
lemma gam_pos (i : ℕ) {u : ℝ} (hu : 0 < u) : gam i u = mk i u hu := dif_pos hu
lemma idx_gam (i : ℕ) {u : ℝ} (hu : 0 < u) : idx (gam i u) = i := by
  rw [gam_pos i hu]; rfl
lemma rad_gam (i : ℕ) {u : ℝ} (hu : 0 < u) : rad (gam i u) = u := by
  rw [gam_pos i hu]; rfl

lemma gam_self (p : H) : gam (idx p) (rad p) = p := by
  rcases (rad_nonneg p).eq_or_lt with h | h
  · rw [gam_nonpos _ (by rw [← h]; exact lt_irrefl _)]
    exact H_ext _ _ (by rw [idx_o, idx_of_rad p h.symm]) (by rw [rad_o, ← h])
  · exact H_ext _ _ (idx_gam _ h) (rad_gam _ h)

lemma continuous_gam (i : ℕ) : Continuous (gam i) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.mk_one
  intro u v
  rw [Real.dist_eq]
  by_cases hu : 0 < u <;> by_cases hv : 0 < v
  · rw [dist_def, idx_gam i hu, idx_gam i hv, if_pos rfl, rad_gam i hu, rad_gam i hv]
  · rw [gam_nonpos i hv, dist_o_right, rad_gam i hu, abs_of_nonneg (by linarith)]; linarith
  · rw [gam_nonpos i hu, dist_o_left, rad_gam i hv, abs_of_nonpos (by linarith)]; linarith
  · rw [gam_nonpos i hu, gam_nonpos i hv, dist_self]; exact abs_nonneg _

def seg (p : H) : Set H := gam (idx p) '' Icc 0 (rad p)

lemma o_mem_seg (p : H) : o ∈ seg p :=
  ⟨0, ⟨le_rfl, rad_nonneg p⟩, gam_nonpos _ (lt_irrefl 0)⟩
lemma self_mem_seg (p : H) : p ∈ seg p :=
  ⟨rad p, ⟨rad_nonneg p, le_rfl⟩, gam_self p⟩
lemma seg_preconn (p : H) : IsPreconnected (seg p) :=
  isPreconnected_Icc.image _ (continuous_gam _).continuousOn
lemma rad_le_of_mem_seg {p q : H} (h : q ∈ seg p) : rad q ≤ rad p := by
  obtain ⟨u, hu, rfl⟩ := h
  by_cases h0 : 0 < u
  · rw [rad_gam _ h0]; exact hu.2
  · rw [gam_nonpos _ h0, rad_o]; exact rad_nonneg p

noncomputable instance : ConnectedSpace H := by
  rw [connectedSpace_iff_univ]
  refine ⟨⟨o, mem_univ _⟩, isPreconnected_of_forall o ?_⟩
  intro y _
  exact ⟨seg y, subset_univ _, o_mem_seg y, self_mem_seg y, seg_preconn y⟩

lemma continuous_rad : Continuous rad := lipschitz_rad.continuous

lemma eq_o_of_rad {p : H} (h : rad p = 0) : p = o :=
  H_ext _ _ (by rw [idx_o, idx_of_rad p h]) (by rw [rad_o, h])

lemma ball_o_preconn (r : ℝ) : IsPreconnected (Metric.ball o r) := by
  apply isPreconnected_of_forall o
  intro y hy
  refine ⟨seg y, ?_, o_mem_seg y, self_mem_seg y, seg_preconn y⟩
  intro q hq
  rw [Metric.mem_ball, dist_o_right] at hy ⊢
  exact lt_of_le_of_lt (rad_le_of_mem_seg hq) hy

lemma ball_eq (p : H) (r : ℝ) (hr : r ≤ rad p) :
    Metric.ball p r = gam (idx p) '' Ioo (rad p - r) (rad p + r) := by
  ext q
  rw [Metric.mem_ball, dist_def]
  constructor
  · intro h
    by_cases hi : idx q = idx p
    · rw [if_pos hi, abs_lt] at h
      refine ⟨rad q, ⟨by linarith, by linarith⟩, ?_⟩
      rw [← hi]; exact gam_self q
    · rw [if_neg hi] at h
      linarith [rad_nonneg q]
  · rintro ⟨u, hu, rfl⟩
    have hu0 : 0 < u := by linarith [hu.1]
    rw [idx_gam _ hu0, if_pos rfl, rad_gam _ hu0, abs_lt]
    constructor <;> linarith [hu.1, hu.2]

noncomputable instance : LocallyConnectedSpace H := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro p U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  rcases (rad_nonneg p).eq_or_lt with h | h
  · have hp : p = o := eq_o_of_rad h.symm
    rw [hp] at hεU ⊢
    exact ⟨Metric.ball o ε, Metric.ball_mem_nhds _ hε, ball_o_preconn ε, hεU⟩
  · refine ⟨Metric.ball p (min ε (rad p)), Metric.ball_mem_nhds _ (lt_min hε h), ?_, ?_⟩
    · rw [ball_eq p _ (min_le_right _ _)]
      exact isPreconnected_Ioo.image _ (continuous_gam _).continuousOn
    · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hεU

noncomputable instance : CompleteSpace H := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hr : CauchySeq (fun n => rad (u n)) := hu.map lipschitz_rad.uniformContinuous
  obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete hr
  have ht0 : 0 ≤ t := ge_of_tendsto' ht (fun n => rad_nonneg _)
  rcases ht0.eq_or_lt with h0 | h0
  · refine ⟨o, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_o_right]
    rw [← h0] at ht
    exact ht
  · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (t/2) (by linarith)
    have hev : ∀ᶠ n in atTop, t/2 < rad (u n) := ht.eventually (lt_mem_nhds (by linarith))
    obtain ⟨M, hM⟩ := eventually_atTop.mp hev
    have hidx : ∀ n ≥ max N M, idx (u n) = idx (u (max N M)) := by
      intro n hn
      by_contra hne
      have h1 := hN n (le_trans (le_max_left _ _) hn) (max N M) (le_max_left _ _)
      rw [dist_def, if_neg hne] at h1
      linarith [hM n (le_trans (le_max_right _ _) hn), hM (max N M) (le_max_right _ _)]
    refine ⟨gam (idx (u (max N M))) t, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    have hd : ∀ᶠ n in atTop, dist (u n) (gam (idx (u (max N M))) t) = |rad (u n) - t| := by
      filter_upwards [eventually_ge_atTop (max N M)] with n hn
      rw [dist_def, idx_gam _ h0, rad_gam _ h0, if_pos (hidx n hn)]
    have hlim : Tendsto (fun n => |rad (u n) - t|) atTop (𝓝 0) := by
      have := (ht.sub_const t).abs
      simpa using this
    exact hlim.congr' (hd.mono fun n hn => hn.symm)

lemma rad_gam' (i : ℕ) {u : ℝ} (hu : 0 ≤ u) : rad (gam i u) = u := by
  rcases hu.eq_or_lt with h | h
  · rw [gam_nonpos i (by rw [← h]; exact lt_irrefl _), rad_o]; exact h
  · exact rad_gam i h

/-- rescale spine `i` by the factor `i + 1` -/
noncomputable def psi (p : H) : H := gam (idx p) (((idx p : ℝ) + 1) * rad p)
noncomputable def phi (p : H) : H := gam (idx p) (rad p / ((idx p : ℝ) + 1))

lemma cpos (i : ℕ) : (0:ℝ) < (i : ℝ) + 1 := by positivity

lemma rad_psi (p : H) : rad (psi p) = ((idx p : ℝ) + 1) * rad p :=
  rad_gam' _ (mul_nonneg (cpos _).le (rad_nonneg p))
lemma rad_phi (p : H) : rad (phi p) = rad p / ((idx p : ℝ) + 1) :=
  rad_gam' _ (div_nonneg (rad_nonneg p) (cpos _).le)
lemma idx_psi (p : H) : idx (psi p) = idx p := by
  unfold psi
  rcases (rad_nonneg p).eq_or_lt with h | h
  · rw [← h, mul_zero, gam_nonpos _ (lt_irrefl _), idx_o, idx_of_rad p h.symm]
  · exact idx_gam _ (mul_pos (cpos _) h)
lemma idx_phi (p : H) : idx (phi p) = idx p := by
  unfold phi
  rcases (rad_nonneg p).eq_or_lt with h | h
  · rw [← h, zero_div, gam_nonpos _ (lt_irrefl _), idx_o, idx_of_rad p h.symm]
  · exact idx_gam _ (div_pos h (cpos _))

lemma phi_psi (p : H) : phi (psi p) = p := by
  apply H_ext
  · rw [idx_phi, idx_psi]
  · rw [rad_phi, idx_psi, rad_psi]
    have := (cpos (idx p)).ne'
    field_simp
lemma psi_phi (p : H) : psi (phi p) = p := by
  apply H_ext
  · rw [idx_psi, idx_phi]
  · rw [rad_psi, idx_phi, rad_phi]
    have := (cpos (idx p)).ne'
    field_simp

noncomputable def psiE : H ≃ H := ⟨psi, phi, phi_psi, psi_phi⟩

lemma continuous_phi : Continuous phi := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.mk_one
  intro p q
  rw [dist_def, dist_def, idx_phi, idx_phi, rad_phi, rad_phi]
  have hp := rad_nonneg p
  have hq := rad_nonneg q
  have cp : (1:ℝ) ≤ (idx p : ℝ) + 1 := by linarith [(Nat.cast_nonneg (idx p) : (0:ℝ) ≤ idx p)]
  have cq : (1:ℝ) ≤ (idx q : ℝ) + 1 := by linarith [(Nat.cast_nonneg (idx q) : (0:ℝ) ≤ idx q)]
  by_cases hi : idx p = idx q
  · rw [if_pos hi, if_pos hi, hi, ← sub_div, abs_div, abs_of_pos (cpos _)]
    exact div_le_self (abs_nonneg _) cq
  · rw [if_neg hi, if_neg hi]
    exact add_le_add (div_le_self hp cp) (div_le_self hq cq)

lemma psi_o : psi o = o := by
  unfold psi
  rw [rad_o, mul_zero]
  exact gam_nonpos _ (lt_irrefl _)

lemma pos_of_mul_pos_of_pos_left' (i : ℕ) (u : ℝ) (h : 0 < ((i : ℝ) + 1) * u) : 0 < u := by
  have := cpos i
  by_contra hu
  push_neg at hu
  nlinarith

lemma psi_gam (i : ℕ) (u : ℝ) : psi (gam i u) = gam i (((i : ℝ) + 1) * u) := by
  by_cases hu : 0 < u
  · unfold psi
    rw [idx_gam i hu, rad_gam i hu]
  · rw [gam_nonpos i hu, psi_o, gam_nonpos]
    intro h
    exact hu (pos_of_mul_pos_of_pos_left' i u h)

lemma continuous_psi_gam (i : ℕ) : Continuous (fun u => psi (gam i u)) := by
  have e : (fun u => psi (gam i u)) = fun u => gam i (((i : ℝ) + 1) * u) := funext (psi_gam i)
  rw [e]
  exact (continuous_gam i).comp (continuous_const.mul continuous_id)

lemma ht_o (i : ℕ) : ht i o = 0 := by
  unfold ht; split_ifs <;> simp [rad_o]

lemma of_ht_pos {i : ℕ} {r : H} (h : 0 < ht i r) : idx r = i ∧ rad r = ht i r := by
  unfold ht at h ⊢
  split_ifs at h ⊢ with hi
  · exact ⟨hi, rfl⟩
  · linarith [rad_nonneg r]

lemma rad_of_ht_zero {i : ℕ} {r : H} (h : ht i r = 0) : rad r = 0 := by
  unfold ht at h
  split_ifs at h <;> linarith

lemma ht_self (p : H) : ht (idx p) p = rad p := by
  unfold ht; rw [if_pos rfl]

lemma mem_of_ht {s : Set H} (hs : IsPreconnected s) {a b : H} (ha : a ∈ s) (hb : b ∈ s)
    (i : ℕ) (v : ℝ) (h1 : ht i a ≤ v) (h2 : v ≤ ht i b) : ∃ r ∈ s, ht i r = v :=
  (hs.image (ht i) (continuous_ht i).continuousOn).ordConnected.out
    ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨h1, h2⟩

lemma star {s : Set H} (hs : IsPreconnected s) (ho : o ∈ s) {p : H} (hp : p ∈ s) :
    seg p ⊆ s := by
  rintro _ ⟨u, hu, rfl⟩
  by_cases hu0 : 0 < u
  · obtain ⟨r, hr, hru⟩ := mem_of_ht hs ho hp (idx p) u (by rw [ht_o]; exact hu.1)
      (by rw [ht_self]; exact hu.2)
    obtain ⟨h1, h2⟩ := of_ht_pos (by rw [hru]; exact hu0 : 0 < ht (idx p) r)
    have : gam (idx p) u = r := H_ext _ _ (by rw [idx_gam _ hu0, h1]) (by rw [rad_gam _ hu0, h2, hru])
    rw [this]; exact hr
  · rw [gam_nonpos _ hu0]; exact ho

lemma psi_preconn (s : Set H) (hs : IsPreconnected s) : IsPreconnected (psi '' s) := by
  by_cases ho : o ∈ s
  · apply isPreconnected_of_forall o
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨psi '' seg p, image_mono (star hs ho hp), ⟨o, o_mem_seg p, psi_o⟩,
      ⟨p, self_mem_seg p, rfl⟩, ?_⟩
    unfold seg
    rw [image_image]
    exact isPreconnected_Icc.image _ (continuous_psi_gam _).continuousOn
  · rcases s.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
    · simp [isPreconnected_empty]
    · have hpos : ∀ q ∈ s, 0 < ht (idx p0) q := by
        intro q hq
        by_contra hneg
        push_neg at hneg
        obtain ⟨r, hr, hr0⟩ := mem_of_ht hs hq hp0 (idx p0) 0 hneg
          (by rw [ht_self]; exact rad_nonneg p0)
        exact ho (eq_o_of_rad (rad_of_ht_zero hr0) ▸ hr)
      have e : psi '' s =
          (fun p => gam (idx p0) (((idx p0 : ℝ) + 1) * ht (idx p0) p)) '' s := by
        apply image_congr
        intro q hq
        obtain ⟨h1, h2⟩ := of_ht_pos (hpos q hq)
        unfold psi
        rw [h1, h2]
      rw [e]
      exact hs.image _
        ((continuous_gam _).comp (continuous_const.mul (continuous_ht _))).continuousOn

lemma preconn_of_psi (s : Set H) (hs : IsPreconnected (psi '' s)) : IsPreconnected s := by
  have h := hs.image phi continuous_phi.continuousOn
  rw [image_image] at h
  simpa [phi_psi] using h

lemma not_cont_psi : ¬ Continuous (fun p : H => rad (psi p)) := by
  intro hc
  have hx : Tendsto (fun n : ℕ => gam (n + 1) (1 / ((n : ℝ) + 2))) atTop (𝓝 o) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have e : (fun n : ℕ => dist (gam (n + 1) (1 / ((n : ℝ) + 2))) o) =
        fun n : ℕ => 1 / ((n : ℝ) + 2) := by
      funext n
      rw [dist_o_right, rad_gam _ (by positivity)]
    rw [e]
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h1 := (hc.tendsto o).comp hx
  have e2 : ((fun p : H => rad (psi p)) ∘ fun n : ℕ => gam (n + 1) (1 / ((n : ℝ) + 2))) =
      fun _ => (1 : ℝ) := by
    funext n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    simp only [Function.comp]
    rw [rad_psi, idx_gam _ hpos, rad_gam _ hpos]
    push_cast
    field_simp
    ring
  rw [e2] at h1
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [rad_psi, rad_o, mul_zero] at h2
  norm_num at h2

lemma aux_ind {X Y : Type} [TopologicalSpace Y] (f : X → Y) :
    @Topology.IsInducing X Y (TopologicalSpace.induced f inferInstance) _ f := by
  letI : TopologicalSpace X := TopologicalSpace.induced f inferInstance
  exact ⟨rfl⟩

lemma aux_comp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    (hf : Topology.IsInducing f) (g : Y → ℝ) (hg : Continuous g) :
    Continuous (fun x => g (f x)) := hg.comp hf.continuous

lemma aux_pre {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    (hf : Topology.IsInducing f) (s : Set X) :
    IsPreconnected (f '' s) ↔ IsPreconnected s := hf.isPreconnected_image

lemma transfer {X Y : Type} [MetricSpace Y] [CompleteSpace Y] [ConnectedSpace Y]
    [LocallyConnectedSpace Y] (e : X ≃ Y) :
    @CompleteSpace X
      (MetricSpace.induced e e.injective inferInstance).toPseudoMetricSpace.toUniformSpace ∧
    @ConnectedSpace X (MetricSpace.induced e e.injective
      inferInstance).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ∧
    @LocallyConnectedSpace X (MetricSpace.induced e e.injective
      inferInstance).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  letI : MetricSpace X := MetricSpace.induced e e.injective inferInstance
  have hiso : Isometry e := Isometry.of_dist_eq (fun x y => rfl)
  let ie : X ≃ᵢ Y := IsometryEquiv.mk e hiso
  exact ⟨ie.completeSpace, ie.symm.surjective.connectedSpace ie.symm.continuous,
    ie.toHomeomorph.isOpenEmbedding.locallyConnectedSpace⟩

/-- the second metric on the hedgehog: spine `i` is stretched by the factor `i + 1` -/
noncomputable def dq : MetricSpace H := MetricSpace.induced psiE psiE.injective inferInstance

theorem final : ¬ (type_of% @OMA.S_mo_126897.main) := by
  intro h
  obtain ⟨c1, c2, c3⟩ := transfer psiE
  have hind : @Topology.IsInducing H H
      dq.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ psi := aux_ind psi
  have hsame : ∀ s : Set H, IsPreconnected s ↔
      @IsPreconnected H dq.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace s := by
    intro s
    constructor
    · intro hs
      exact (@aux_pre H H dq.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ psi hind s).mp
        (psi_preconn s hs)
    · intro hs
      exact preconn_of_psi s
        ((@aux_pre H H dq.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ psi hind s).mpr hs)
  have key := h H instH dq inferInstance inferInstance inferInstance c1 c2 c3 ?_
  · have hc := @aux_comp H H dq.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ psi hind
      rad continuous_rad
    rw [← key] at hc
    exact not_cont_psi hc
  · intro s
    constructor
    · rintro ⟨hne, hs⟩
      exact ⟨hne, (hsame s).mp hs⟩
    · rintro ⟨hne, hs⟩
      exact ⟨hne, (hsame s).mpr hs⟩

end OMA.MO126897

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126897.main) :=
  OMA.MO126897.final
