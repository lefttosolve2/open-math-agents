import OMAStatements.S_arxiv_2306_14550
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
An explicit coefficient collision for the adaptive time-focused transform.
The indicator of [-1/100,1/100] and twice that signal have equal transforms:
a flat-top window and focus values 4 and 1 match their central amplitudes;
the common focus 8 suppresses the window outside the central interval.
The central focus is a continuous bounded functional on L2, giving the required
smooth compact approximation property by Mathlib density.

Source framework: Pierre Warion and Bruno Torresani, arXiv:2306.14550;
DOI 10.1007/s43670-024-00091-z (refereed, 2024).
Formal statement and definitions: @marcusbuffett, PR #58265.
The collision construction and its Lean proof are original to this submission.
-/


open MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal
open OMA.S_arxiv_2306_14550

namespace AdaptiveCollision

noncomputable section

def profile (a t : ℝ) : ℝ :=
  if t < -2 then 1 else if t = -2 then 8 else
  if t < -(1/5 : ℝ) then 8 else if t = -(1/5 : ℝ) then a else
  if t < (1/5 : ℝ) then a else if t = (1/5 : ℝ) then a else
  if t < 2 then 8 else if t = 2 then 8 else 1

lemma profile_pieces (a : ℝ) : Pieces (profile a) := by
  exact Pieces.cut (-2) 8 (.continuous continuous_const)
    (Pieces.cut (-(1/5 : ℝ)) a (.continuous continuous_const)
      (Pieces.cut (1/5 : ℝ) a (.continuous continuous_const)
        (Pieces.cut 2 8 (.continuous continuous_const) (.continuous continuous_const))))

lemma profile_bounds {a : ℝ} (ha : 1 ≤ a) (hb : a ≤ 4) (t : ℝ) :
    1 ≤ profile a t ∧ profile a t ≤ 8 := by
  unfold profile
  split_ifs <;> constructor <;> linarith

lemma profile_central {a t : ℝ} (ht : |t| ≤ 1/5) : profile a t = a := by
  have ht' := abs_le.mp ht
  unfold profile
  split_ifs <;> grind

lemma profile_middle {a t : ℝ} (ht : 1/5 < |t|) (ht' : |t| ≤ 2) :
    profile a t = 8 := by
  have hab := abs_le.mp ht'
  rcases lt_abs.mp ht with h | h
  · unfold profile
    split_ifs <;> grind
  · unfold profile
    split_ifs <;> grind

lemma profile_far {a t : ℝ} (ht : 2 < |t|) : profile a t = 1 := by
  rcases lt_abs.mp ht with h | h
  · unfold profile
    split_ifs <;> grind
  · unfold profile
    split_ifs <;> grind

lemma profile_dist (a b t : ℝ) : |profile a t - profile b t| ≤ |a-b| := by
  unfold profile
  split_ifs <;> simp [abs_nonneg]

lemma profile_limits (a : ℝ) :
    Tendsto (profile a) atBot (𝓝 1) ∧ Tendsto (profile a) atTop (𝓝 1) := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (-2 : ℝ)] with t ht
    simp [profile, ht]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with t ht
    exact (profile_far (lt_of_lt_of_le ht (le_abs_self t))).symm

lemma profile_admissible (a : Signal → ℝ) (hc : Continuous a)
    (hlo : ∀ f, 1 ≤ a f) (hhi : ∀ f, a f ≤ 4) :
    AdmissibleFocus (fun f t => profile (a f) t) := by
  refine ⟨fun f t => (profile_bounds (hlo f) (hhi f) t).1, ?_,
    fun f => profile_limits (a f), ?_⟩
  · intro f x y
    exact ⟨profile (a f), profile_pieces _, fun _ _ => rfl⟩
  · intro f
    have hd := Lp.dense_hasCompactSupport_contDiff (F := ℂ) (μ := (volume : Measure ℝ))
      (p := (2 : ℝ≥0∞)) (by norm_num)
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.mp (hd f)
    refine ⟨u, hu, hut, ?_⟩
    intro ε hε
    have hat : Tendsto (fun n => a (u n)) atTop (𝓝 (a f)) :=
      hc.continuousAt.tendsto.comp hut
    filter_upwards [Metric.tendsto_nhds.mp hat ε hε] with n hn t
    exact lt_of_le_of_lt (profile_dist _ _ _) (by simpa [Real.dist_eq] using hn)

def windowR (x : ℝ) : ℝ := max 0 (min 1 (3 - 2 * |x|))
def window (x : ℝ) : ℂ := (windowR x : ℂ)

lemma window_one {x : ℝ} (hx : |x| ≤ 1) : window x = 1 := by
  unfold window windowR
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  norm_num

lemma window_zero {x : ℝ} (hx : 3/2 ≤ |x|) : window x = 0 := by
  unfold window windowR
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  rfl

lemma window_cont : Continuous window := by
  unfold window windowR
  fun_prop

lemma window_compact : HasCompactSupport window := by
  refine HasCompactSupport.intro (K := Icc (-2 : ℝ) 2) isCompact_Icc ?_
  intro x hx
  apply window_zero
  have hor : x < -2 ∨ 2 < x := by simpa only [mem_Icc, not_and_or, not_le] using hx
  rcases hor with h|h
  · linarith [neg_le_abs x]
  · linarith [le_abs_self x]

lemma window_at_zero : window 0 = 1 := window_one (by norm_num)

lemma window_small {x t : ℝ} (hx : |x| ≤ 1/100) (ht : |t| ≤ 1/5) :
    window (4*(x-t)) = 1 ∧ window (x-t) = 1 := by
  have hb : |x-t| ≤ 1/100 + 1/5 := (abs_sub x t).trans (add_le_add hx ht)
  constructor
  · apply window_one
    rw [abs_mul]
    norm_num
    linarith
  · apply window_one
    linarith

lemma window_outer {x t : ℝ} (hx : |x| ≤ 1/100) (ht : 1/5 < |t|) :
    window (8*(x-t)) = 0 := by
  apply window_zero
  have hb : |t| ≤ |x-t| + |x| := by
    calc |t| = |(t-x)+x| := by congr 1 <;> ring
         _ ≤ |t-x| + |x| := abs_add_le _ _
         _ = |x-t| + |x| := by rw [abs_sub_comm t x]
  rw [abs_mul]
  norm_num
  linarith

lemma window_far {x t : ℝ} (hx : |x| ≤ 1/100) (ht : 2 < |t|) :
    window (x-t) = 0 := by
  apply window_zero
  have hb : |t| ≤ |x-t| + |x| := by
    calc |t| = |(t-x)+x| := by congr 1 <;> ring
         _ ≤ |t-x| + |x| := abs_add_le _ _
         _ = |x-t| + |x| := by rw [abs_sub_comm t x]
  linarith


def sample : Signal :=
  indicatorConstLp 2 (s := Icc (-(1/100 : ℝ)) (1/100)) measurableSet_Icc
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (1 : ℂ)

def doubled : Signal := (2 : ℝ) • sample

lemma sample_ae : sample =ᵐ[volume]
    (Icc (-(1/100 : ℝ)) (1/100)).indicator (fun _ => (1 : ℂ)) :=
  indicatorConstLp_coeFn

lemma sample_norm_pos : 0 < ‖sample‖ := by
  rw [sample, norm_indicatorConstLp (by norm_num) (by norm_num)]
  norm_num [measureReal_def, Real.volume_Icc]
  positivity

lemma doubled_norm : ‖doubled‖ = 2 * ‖sample‖ := by
  simp [doubled, norm_smul]

lemma sample_ne_doubled : sample ≠ doubled := by
  intro h
  have he := congrArg norm h
  rw [doubled_norm] at he
  linarith [sample_norm_pos]

def amplitude (f : Signal) : ℝ := max 1 (min 4 (7 - 3 * ‖f‖ / ‖sample‖))

lemma amplitude_cont : Continuous amplitude := by
  unfold amplitude
  fun_prop

lemma amplitude_bounds (f : Signal) : 1 ≤ amplitude f ∧ amplitude f ≤ 4 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma amplitude_sample : amplitude sample = 4 := by
  have hn := sample_norm_pos.ne'
  have he : (7 : ℝ) - 3 * ‖sample‖ / ‖sample‖ = 4 := by
    field_simp
    ring
  simp [amplitude, he]

lemma amplitude_doubled : amplitude doubled = 1 := by
  have hn := sample_norm_pos.ne'
  have he : (7 : ℝ) - 3 * ‖doubled‖ / ‖sample‖ = 1 := by
    rw [doubled_norm]
    field_simp
    ring
  simp [amplitude, he]

def focus (f : Signal) (t : ℝ) : ℝ := profile (amplitude f) t

lemma focus_admissible : AdmissibleFocus focus :=
  profile_admissible amplitude amplitude_cont
    (fun f => (amplitude_bounds f).1) (fun f => (amplitude_bounds f).2)

lemma focus_bound (f : Signal) (t : ℝ) : focus f t ≤ 8 :=
  (profile_bounds (amplitude_bounds f).1 (amplitude_bounds f).2 t).2

lemma focus_sample (t : ℝ) : focus sample t = profile 4 t := by
  simp [focus, amplitude_sample]

lemma focus_doubled (t : ℝ) : focus doubled t = profile 1 t := by
  simp [focus, amplitude_doubled]

lemma doubled_ae : doubled =ᵐ[volume] fun x => (2 : ℂ) * sample x := by
  filter_upwards [Lp.coeFn_smul (2 : ℝ) sample] with x hx
  simpa [doubled, Complex.real_smul] using hx


lemma coefficient_collision (γ : ℝ → ℝ) :
    coefficients γ window focus sample = coefficients γ window focus doubled := by
  funext t freq
  unfold coefficients
  apply integral_congr_ae
  filter_upwards [sample_ae, doubled_ae] with x hs hd
  by_cases hx : x ∈ Icc (-(1/100 : ℝ)) (1/100)
  · have hxa : |x| ≤ 1/100 := abs_le.mpr hx
    by_cases ht : |t| ≤ 1/5
    · rw [focus_sample, focus_doubled, profile_central ht, profile_central ht]
      have hw := window_small hxa ht
      simp only [one_mul, hw.1, hw.2, mul_one]
      rw [hd]
      norm_num
      ring
    · have ht' : 1/5 < |t| := lt_of_not_ge ht
      by_cases ht2 : |t| ≤ 2
      · rw [focus_sample, focus_doubled, profile_middle ht' ht2,
          profile_middle ht' ht2, window_outer hxa ht']
        simp
      · have ht2' : 2 < |t| := lt_of_not_ge ht2
        rw [focus_sample, focus_doubled, profile_far ht2', profile_far ht2']
        simp [window_far hxa ht2']
  · have hz : sample x = 0 := hs.trans (indicator_of_notMem hx _)
    simp [hz, hd]

lemma complete : ∀ (γ : ℝ ≃o ℝ), ContDiff ℝ 1 γ → ContDiff ℝ 1 γ.symm →
    (∀ x, γ (-x) = -γ x) → ∃ (h : ℝ → ℂ) (σ : Signal → ℝ → ℝ),
    Continuous h ∧ HasCompactSupport h ∧ h 0 = 1 ∧ AdmissibleFocus σ ∧
    (∀ f t, σ f t ≤ 8) ∧ ¬ Function.Injective (coefficients γ h σ) := by
  intro γ _ _ _
  refine ⟨window, focus, window_cont, window_compact, window_at_zero,
    focus_admissible, focus_bound, ?_⟩
  intro hi
  exact sample_ne_doubled (hi (coefficient_collision γ))

end
end AdaptiveCollision


theorem OMA.solution : type_of% @OMA.S_arxiv_2306_14550.main :=
  AdaptiveCollision.complete
