import OMAStatements.S_mo_126897
import Mathlib

/-
Disproof. Carrier: the hedgehog with countably many unbounded spokes, i.e. pairs (n, t) with
t ≥ 0 and all (n, 0) identified (normalised to n = 0). First metric: the hedgehog metric
(|s - t| on one spoke, s + t across spokes). Second metric: the pullback of the hedgehog metric
along the bijection φ (n, t) = (n, t / (n + 1)), so it is isometric to the first one and inherits
completeness, connectedness and local connectedness. A connected set containing the centre is
star-shaped (intermediate value theorem for the 1-Lipschitz signed height), and star-shaped sets
are connected; away from the centre the inverse of φ is continuous. Hence both metrics have the
same connected sets, but the points (n, 1) converge to the centre only for the second metric.
-/

namespace HH

def X : Type := {p : ℕ × ℝ // 0 ≤ p.2 ∧ (p.2 = 0 → p.1 = 0)}

def sp (p : X) : ℕ := p.1.1
def ht (p : X) : ℝ := p.1.2

lemma ht_nonneg (p : X) : 0 ≤ ht p := p.2.1
lemma sp_eq_zero {p : X} (h : ht p = 0) : sp p = 0 := p.2.2 h
lemma ext' {p q : X} (h1 : sp p = sp q) (h2 : ht p = ht q) : p = q :=
  Subtype.ext (Prod.ext h1 h2)

noncomputable instance instX : MetricSpace X where
  dist p q := if sp p = sp q then |ht p - ht q| else ht p + ht q
  dist_self p := by simp
  dist_comm p q := by
    by_cases h : sp p = sp q
    · rw [if_pos h, if_pos h.symm, abs_sub_comm]
    · rw [if_neg h, if_neg (Ne.symm h), add_comm]
  dist_triangle p q r := by
    have hp := ht_nonneg p
    have hq := ht_nonneg q
    have hr := ht_nonneg r
    have a1 := le_abs_self (ht p - ht q)
    have a2 := neg_abs_le (ht p - ht q)
    have a3 := le_abs_self (ht q - ht r)
    have a4 := neg_abs_le (ht q - ht r)
    split_ifs <;> first | (exfalso; omega) | (rw [abs_le]; constructor <;> linarith) | linarith
  eq_of_dist_eq_zero := by
    intro p q h
    split_ifs at h with h1
    · exact ext' h1 (sub_eq_zero.mp (abs_eq_zero.mp h))
    · have hp := ht_nonneg p
      have hq := ht_nonneg q
      have h2 : ht p = 0 := by linarith
      have h3 : ht q = 0 := by linarith
      exact absurd ((sp_eq_zero h2).trans (sp_eq_zero h3).symm) h1

lemma dist_def (p q : X) :
    dist p q = if sp p = sp q then |ht p - ht q| else ht p + ht q := rfl

def c : X := ⟨(0, 0), le_refl _, fun _ => rfl⟩

lemma dist_c (p : X) : dist p c = ht p := by
  rw [dist_def]
  show (if sp p = 0 then |ht p - 0| else ht p + 0) = ht p
  split_ifs <;> simp [abs_of_nonneg (ht_nonneg p)]

noncomputable def mk (n : ℕ) (t : ℝ) : X :=
  if h : 0 < t then ⟨(n, t), h.le, fun h0 => absurd h0 h.ne'⟩ else c

lemma sp_mk {n : ℕ} {t : ℝ} (h : 0 < t) : sp (mk n t) = n := by simp [mk, h, sp]

lemma ht_mk {n : ℕ} {t : ℝ} (h : 0 ≤ t) : ht (mk n t) = t := by
  by_cases h' : 0 < t
  · simp [mk, h', ht]
  · have h0 : t = 0 := le_antisymm (not_lt.mp h') h
    simp [mk, h0, ht, c]

lemma mk_nonpos {n : ℕ} {t : ℝ} (h : t ≤ 0) : mk n t = c := by simp [mk, not_lt.mpr h]

lemma mk_self (p : X) : mk (sp p) (ht p) = p := by
  by_cases h : 0 < ht p
  · exact ext' (sp_mk h) (ht_mk h.le)
  · have h0 : ht p = 0 := le_antisymm (not_lt.mp h) (ht_nonneg p)
    rw [mk_nonpos (not_lt.mp h)]
    exact ext' (sp_eq_zero h0).symm h0.symm

lemma mk_lip (n : ℕ) (s t : ℝ) : dist (mk n s) (mk n t) ≤ |s - t| := by
  rcases lt_or_ge 0 s with hs | hs <;> rcases lt_or_ge 0 t with ht' | ht'
  · rw [dist_def, sp_mk hs, sp_mk ht', ht_mk hs.le, ht_mk ht'.le, if_pos rfl]
  · rw [mk_nonpos ht', dist_c, ht_mk hs.le]
    exact (by linarith : s ≤ s - t).trans (le_abs_self _)
  · rw [mk_nonpos hs, dist_comm, dist_c, ht_mk ht'.le]
    exact (by linarith : t ≤ -(s - t)).trans (neg_le_abs _)
  · rw [mk_nonpos hs, mk_nonpos ht', dist_self]
    exact abs_nonneg _

lemma mk_cont (n : ℕ) : Continuous (mk n) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun s t => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact mk_lip n s t).continuous

noncomputable def fn (n : ℕ) (p : X) : ℝ := if sp p = n then ht p else - ht p

lemma fn_lip (n : ℕ) (p q : X) : |fn n p - fn n q| ≤ dist p q := by
  have hp := ht_nonneg p
  have hq := ht_nonneg q
  have a1 := le_abs_self (ht p - ht q)
  have a2 := neg_abs_le (ht p - ht q)
  rw [dist_def]
  unfold fn
  split_ifs <;> first | (exfalso; omega) | (rw [abs_le]; constructor <;> linarith)

lemma fn_cont (n : ℕ) : Continuous (fn n) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun p q => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact fn_lip n p q).continuous

def Star (T : Set X) : Prop := ∀ p ∈ T, ∀ s ∈ Set.Icc 0 (ht p), mk (sp p) s ∈ T

lemma star_conn {T : Set X} (hT : Star T) (hne : T.Nonempty) : IsConnected T := by
  refine ⟨hne, isPreconnected_of_forall c fun y hy => ?_⟩
  refine ⟨mk (sp y) '' Set.Icc 0 (ht y), ?_, ⟨0, ⟨le_rfl, ht_nonneg y⟩, mk_nonpos le_rfl⟩,
    ⟨ht y, ⟨ht_nonneg y, le_rfl⟩, mk_self y⟩, isPreconnected_Icc.image _ (mk_cont _).continuousOn⟩
  rintro _ ⟨s, hs, rfl⟩
  exact hT y hy s hs

lemma fn_c (n : ℕ) : fn n c = 0 := by
  show (if sp c = n then (0 : ℝ) else -0) = 0
  simp

lemma fn_self (p : X) : fn (sp p) p = ht p := if_pos rfl

lemma conn_star {T : Set X} (hT : IsPreconnected T) (hc : c ∈ T) : Star T := by
  intro p hp s hs
  have h1 := hT.intermediate_value hc hp (fn_cont (sp p)).continuousOn
  rw [fn_c, fn_self] at h1
  obtain ⟨q, hq, hqs⟩ := h1 hs
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0, mk_nonpos le_rfl]
    exact hc
  · have h2 : sp q = sp p := by
      by_contra hne
      have h3 : fn (sp p) q = - ht q := if_neg hne
      have h4 := ht_nonneg q
      linarith
    have h3 : ht q = s := by
      rw [← hqs]
      exact (if_pos h2).symm
    have h4 : mk (sp p) s = q := ext' ((sp_mk h0).trans h2.symm) ((ht_mk h0.le).trans h3.symm)
    rw [h4]
    exact hq

instance connX : ConnectedSpace X :=
  connectedSpace_iff_univ.mpr (star_conn (fun _ _ _ _ => Set.mem_univ _) ⟨c, Set.mem_univ _⟩)

instance lcX : LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  by_cases hx : 0 < ht x
  · have hr0 : 0 < min ε (ht x) := lt_min hε hx
    refine ⟨Metric.ball x (min ε (ht x)), Metric.ball_mem_nhds x hr0, ?_,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hεU⟩
    refine isPreconnected_of_forall x fun y hy => ?_
    have hy' : dist y x < min ε (ht x) := hy
    have hr1 : min ε (ht x) ≤ ht x := min_le_right _ _
    have hsp : sp y = sp x := by
      by_contra hne
      rw [dist_def, if_neg hne] at hy'
      have h1 := ht_nonneg y
      linarith
    rw [dist_def, if_pos hsp] at hy'
    refine ⟨mk (sp x) '' Set.uIcc (ht x) (ht y), ?_, ⟨ht x, Set.left_mem_uIcc, mk_self x⟩,
      ⟨ht y, Set.right_mem_uIcc, by rw [← hsp]; exact mk_self y⟩,
      isPreconnected_uIcc.image _ (mk_cont _).continuousOn⟩
    rintro _ ⟨s, hs, rfl⟩
    have hs1 : |s - ht x| ≤ |ht y - ht x| := Set.abs_sub_left_of_mem_uIcc hs
    have hs0 : 0 < s := by
      have h1 : min (ht x) (ht y) ≤ s := hs.1
      have h2 : ht x - min ε (ht x) < ht y := by linarith [(abs_lt.mp hy').1]
      have h3 : 0 < min (ht x) (ht y) := lt_min hx (by linarith)
      linarith
    show dist (mk (sp x) s) x < min ε (ht x)
    rw [dist_def, sp_mk hs0, if_pos rfl, ht_mk hs0.le]
    exact lt_of_le_of_lt hs1 hy'
  · have hx0 : ht x = 0 := le_antisymm (not_lt.mp hx) (ht_nonneg x)
    have hxc : x = c := ext' (sp_eq_zero hx0) hx0
    subst hxc
    refine ⟨Metric.ball c ε, Metric.ball_mem_nhds c hε,
      (star_conn ?_ ⟨c, Metric.mem_ball_self hε⟩).isPreconnected, hεU⟩
    intro p hp s hs
    have hp' : dist p c < ε := hp
    rw [dist_c] at hp'
    show dist (mk (sp p) s) c < ε
    rw [dist_c, ht_mk hs.1]
    exact lt_of_le_of_lt hs.2 hp'

lemma ht_lip (p q : X) : |ht p - ht q| ≤ dist p q := by
  have hp := ht_nonneg p
  have hq := ht_nonneg q
  rw [dist_def]
  split_ifs
  · exact le_rfl
  · rw [abs_le]
    constructor <;> linarith

instance completeX : CompleteSpace X := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcau : CauchySeq (fun k => ht (u k)) := by
    have hl : LipschitzWith 1 ht := LipschitzWith.of_dist_le_mul fun p q => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact ht_lip p q
    exact hl.uniformContinuous.comp_cauchySeq hu
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  have hL0 : 0 ≤ L := ge_of_tendsto' hL fun k => ht_nonneg (u k)
  rcases hL0.eq_or_lt with h0 | h0
  · refine ⟨c, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_c]
    rw [h0]
    exact hL
  · obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.mp hu L h0
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hL (L / 2) (by linarith)
    have hsp : ∀ k ≥ max N1 N2, sp (u k) = sp (u (max N1 N2)) := by
      intro k hk
      by_contra hne
      have h1 := hN1 k (le_trans (le_max_left _ _) hk) (max N1 N2) (le_max_left _ _)
      rw [dist_def, if_neg hne] at h1
      have h2 := hN2 k (le_trans (le_max_right _ _) hk)
      have h3 := hN2 (max N1 N2) (le_max_right _ _)
      rw [Real.dist_eq, abs_lt] at h2 h3
      linarith
    refine ⟨mk (sp (u (max N1 N2))) L, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.mp hL ε hε
    refine ⟨max (max N1 N2) N3, fun k hk => ?_⟩
    rw [dist_def, sp_mk h0, ht_mk h0.le, if_pos (hsp k (le_trans (le_max_left _ _) hk))]
    have h4 := hN3 k (le_trans (le_max_right _ _) hk)
    rwa [Real.dist_eq] at h4

lemma npos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n

noncomputable def φ (p : X) : X :=
  ⟨(sp p, ht p / ((sp p : ℝ) + 1)), div_nonneg (ht_nonneg p) (npos _).le,
    fun h => sp_eq_zero ((div_eq_zero_iff.mp h).resolve_right (npos _).ne')⟩

noncomputable def ψ (p : X) : X :=
  ⟨(sp p, ht p * ((sp p : ℝ) + 1)), mul_nonneg (ht_nonneg p) (npos _).le,
    fun h => sp_eq_zero ((mul_eq_zero.mp h).resolve_right (npos _).ne')⟩

lemma sp_φ (p : X) : sp (φ p) = sp p := rfl
lemma ht_φ (p : X) : ht (φ p) = ht p / ((sp p : ℝ) + 1) := rfl
lemma sp_ψ (p : X) : sp (ψ p) = sp p := rfl
lemma ht_ψ (p : X) : ht (ψ p) = ht p * ((sp p : ℝ) + 1) := rfl

lemma φ_ψ (p : X) : φ (ψ p) = p :=
  ext' rfl (by rw [ht_φ, sp_ψ, ht_ψ]; exact mul_div_cancel_right₀ _ (npos _).ne')

lemma ψ_φ (p : X) : ψ (φ p) = p :=
  ext' rfl (by rw [ht_ψ, sp_φ, ht_φ]; exact div_mul_cancel₀ _ (npos _).ne')

lemma φ_c : φ c = c := ext' rfl (by rw [ht_φ]; show (0 : ℝ) / _ = 0; exact zero_div _)

lemma φ_lip (p q : X) : dist (φ p) (φ q) ≤ dist p q := by
  have hp := ht_nonneg p
  have hq := ht_nonneg q
  have h1 : (1 : ℝ) ≤ (sp p : ℝ) + 1 := by linarith [(Nat.cast_nonneg (sp p) : (0 : ℝ) ≤ sp p)]
  have h2 : (1 : ℝ) ≤ (sp q : ℝ) + 1 := by linarith [(Nat.cast_nonneg (sp q) : (0 : ℝ) ≤ sp q)]
  rw [dist_def, dist_def, sp_φ, sp_φ, ht_φ, ht_φ]
  split_ifs with h
  · rw [h, ← sub_div, abs_div, abs_of_pos (npos (sp q))]
    exact div_le_self (abs_nonneg _) h2
  · exact add_le_add (div_le_self hp h1) (div_le_self hq h2)

lemma φ_cont : Continuous φ :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun p q => by
    rw [NNReal.coe_one, one_mul]
    exact φ_lip p q).continuous

lemma ψ_contAt {q : X} (hq : 0 < ht q) : ContinuousAt ψ q := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hn := npos (sp q)
  refine ⟨min (ht q) (ε / ((sp q : ℝ) + 1)), lt_min hq (div_pos hε hn), fun r hr => ?_⟩
  have h1 : dist r q < ht q := lt_of_lt_of_le hr (min_le_left _ _)
  have h2 : dist r q < ε / ((sp q : ℝ) + 1) := lt_of_lt_of_le hr (min_le_right _ _)
  have hsp : sp r = sp q := by
    by_contra hne
    rw [dist_def, if_neg hne] at h1
    linarith [ht_nonneg r]
  rw [dist_def, if_pos hsp] at h2
  rw [dist_def, sp_ψ, sp_ψ, if_pos hsp, ht_ψ, ht_ψ, hsp, ← sub_mul, abs_mul, abs_of_pos hn]
  exact (lt_div_iff₀ hn).mp h2

lemma ψ_mk (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) : ψ (mk n t) = mk n (t * ((n : ℝ) + 1)) := by
  rcases ht0.eq_or_lt with h | h
  · subst h
    rw [zero_mul, mk_nonpos le_rfl]
    exact ext' rfl (by rw [ht_ψ]; show (0 : ℝ) * _ = 0; exact zero_mul _)
  · have h' : 0 < t * ((n : ℝ) + 1) := mul_pos h (npos n)
    exact ext' (by rw [sp_ψ, sp_mk h, sp_mk h'])
      (by rw [ht_ψ, sp_mk h, ht_mk h.le, ht_mk h'.le])

lemma conn_ψ {T : Set X} (hT : IsConnected T) : IsConnected (ψ '' T) := by
  by_cases hc : c ∈ T
  · have hs := conn_star hT.isPreconnected hc
    refine star_conn ?_ (hT.nonempty.image _)
    rintro _ ⟨p, hp, rfl⟩ s hs'
    rw [sp_ψ]
    rw [ht_ψ] at hs'
    have hn := npos (sp p)
    refine ⟨mk (sp p) (s / ((sp p : ℝ) + 1)),
      hs p hp _ ⟨div_nonneg hs'.1 hn.le, (div_le_iff₀ hn).mpr hs'.2⟩, ?_⟩
    rw [ψ_mk _ (div_nonneg hs'.1 hn.le), div_mul_cancel₀ _ hn.ne']
  · refine hT.image _ fun q hq => (ψ_contAt ?_).continuousWithinAt
    by_contra h
    have h0 : ht q = 0 := le_antisymm (not_lt.mp h) (ht_nonneg q)
    have hqc : q = c := ext' (sp_eq_zero h0) h0
    exact hc (hqc ▸ hq)

lemma conn_iff (S : Set X) : IsConnected (φ '' S) ↔ IsConnected S := by
  constructor
  · intro h
    have hS : ψ '' (φ '' S) = S := by
      rw [Set.image_image]
      simp only [ψ_φ, Set.image_id']
    rw [← hS]
    exact conn_ψ h
  · intro h
    exact h.image _ φ_cont.continuousOn

lemma φ_inj : Function.Injective φ := fun p q h => by rw [← ψ_φ p, ← ψ_φ q, h]

def Y : Type := X

noncomputable instance instY : MetricSpace Y := MetricSpace.induced φ φ_inj instX

noncomputable def e : Y ≃ᵢ X :=
  IsometryEquiv.mk' (φ : Y → X) (ψ : X → Y) φ_ψ (Isometry.of_dist_eq fun _ _ => rfl)

instance completeY : CompleteSpace Y := e.completeSpace

instance connY : ConnectedSpace Y := e.symm.surjective.connectedSpace e.symm.continuous

instance lcY : LocallyConnectedSpace Y := e.toHomeomorph.locallyConnectedSpace

lemma same (s : Set X) : IsConnected s ↔ @IsConnected Y _ s := by
  rw [← conn_iff s]
  exact @Homeomorph.isConnected_image Y X _ _ s e.toHomeomorph

lemma top_ne : instX.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ≠
    instY.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  intro h
  have h1 : @IsOpen X instY.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (@Metric.ball X instX.toPseudoMetricSpace c 1) := by
    rw [← h]
    exact Metric.isOpen_ball
  obtain ⟨ε, hε, hsub⟩ := (@Metric.isOpen_iff Y instY.toPseudoMetricSpace _).mp h1 c
    (@Metric.mem_ball_self X instX.toPseudoMetricSpace c 1 one_pos)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hp : mk n 1 ∈ @Metric.ball Y _ c ε := by
    show dist (φ (mk n 1)) (φ c) < ε
    rw [φ_c, dist_c, ht_φ, sp_mk one_pos, ht_mk zero_le_one]
    exact hn
  have h2 : @dist X _ (mk n 1) c < 1 := hsub hp
  rw [dist_c, ht_mk zero_le_one] at h2
  exact lt_irrefl _ h2

end HH

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126897.main) := by
  intro h
  exact HH.top_ne (h HH.X HH.instX HH.instY HH.completeX HH.connX HH.lcX
    HH.completeY HH.connY HH.lcY HH.same)
