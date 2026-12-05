import OMAStatements.S_mo_297274
import Mathlib

open Filter Topology

/-- The correction term `2 log (|t| + 2) - L` lies in `[0, 2 log 4]`. -/
lemma OMA.aux_bound (L t : ℝ) (hL : 0 ≤ L) (ht : |t| = 2 * Real.cosh (L / 2)) :
    0 ≤ 2 * Real.log (|t| + 2) - L ∧ 2 * Real.log (|t| + 2) - L ≤ 2 * Real.log 4 := by
  rw [ht, Real.cosh_eq]
  have he : 1 ≤ Real.exp (L / 2) := Real.one_le_exp (by linarith)
  have he' : Real.exp (-(L / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpos' : 0 < Real.exp (-(L / 2)) := Real.exp_pos _
  have hlow : Real.exp (L / 2)
      ≤ 2 * ((Real.exp (L / 2) + Real.exp (-(L / 2))) / 2) + 2 := by linarith
  have hup : 2 * ((Real.exp (L / 2) + Real.exp (-(L / 2))) / 2) + 2
      ≤ 4 * Real.exp (L / 2) := by linarith
  have h1 : L / 2 ≤ Real.log (2 * ((Real.exp (L / 2) + Real.exp (-(L / 2))) / 2) + 2) := by
    have h := Real.log_le_log (Real.exp_pos (L / 2)) hlow
    rwa [Real.log_exp] at h
  have h2 : Real.log (2 * ((Real.exp (L / 2) + Real.exp (-(L / 2))) / 2) + 2)
      ≤ Real.log 4 + L / 2 := by
    have h := Real.log_le_log (by linarith) hup
    rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
  constructor <;> linarith

/-- If the sum of a finite family tends to infinity while each ratio converges,
the scale tends to infinity. -/
lemma OMA.aux_r {A I : Type*} (p : Filter A) (G : A → I → ℝ) (F : Finset I) (r : A → ℝ)
    (hr : ∀ s, 0 < r s) (v : I → ℝ)
    (hsum : Tendsto (fun s => ∑ i ∈ F, G s i) p atTop)
    (hG : ∀ i, Tendsto (fun s => G s i / r s) p (𝓝 (v i))) :
    Tendsto r p atTop := by
  have h1 : Tendsto (fun s => ∑ i ∈ F, G s i / r s) p (𝓝 (∑ i ∈ F, v i)) :=
    tendsto_finsetSum F (fun i _ => hG i)
  have h2 : ∀ᶠ s in p, ∑ i ∈ F, G s i / r s < |∑ i ∈ F, v i| + 1 :=
    h1.eventually_lt_const (by linarith [le_abs_self (∑ i ∈ F, v i)])
  have hM : 0 < |∑ i ∈ F, v i| + 1 := by positivity
  have h3 : Tendsto (fun s => (∑ i ∈ F, G s i) / (|∑ i ∈ F, v i| + 1)) p atTop :=
    hsum.atTop_div_const hM
  refine tendsto_atTop_mono' p ?_ h3
  filter_upwards [h2] with s hs
  rw [← Finset.sum_div, div_lt_iff₀ (hr s)] at hs
  rw [div_le_iff₀ hM]
  linarith

/-- A bounded nonnegative term divided by a scale tending to infinity tends to zero. -/
lemma OMA.aux_c {A : Type*} (p : Filter A) (c r : A → ℝ) (K : ℝ)
    (hr : ∀ s, 0 < r s) (hc0 : ∀ s, 0 ≤ c s) (hcK : ∀ s, c s ≤ K)
    (hrt : Tendsto r p atTop) :
    Tendsto (fun s => c s / r s) p (𝓝 0) := by
  have hK : Tendsto (fun s => K / r s) p (𝓝 0) := tendsto_const_nhds.div_atTop hrt
  refine squeeze_zero (fun s => div_nonneg (hc0 s) (hr s).le) (fun s => ?_) hK
  have h1 := hr s
  have h2 := hcK s
  gcongr

theorem OMA.solution : type_of% @OMA.S_mo_297274.main := by
  intro A I p L T F hL hT hsum r hr v hv
  have hb : ∀ s i, 0 ≤ 2 * Real.log (|T s i| + 2) - L s i ∧
      2 * Real.log (|T s i| + 2) - L s i ≤ 2 * Real.log 4 :=
    fun s i => OMA.aux_bound (L s i) (T s i) (hL s i) (hT s i)
  have hcr : Tendsto r p atTop →
      ∀ i, Tendsto (fun s => (2 * Real.log (|T s i| + 2) - L s i) / r s) p (𝓝 0) :=
    fun hrt i => OMA.aux_c p (fun s => 2 * Real.log (|T s i| + 2) - L s i) r
      (2 * Real.log 4) hr (fun s => (hb s i).1) (fun s => (hb s i).2) hrt
  constructor
  · intro h i
    have hrt : Tendsto r p atTop := OMA.aux_r p L F r hr v hsum h
    have h3 := (h i).add (hcr hrt i)
    rw [add_zero] at h3
    refine h3.congr (fun s => ?_)
    ring
  · intro h i
    have hsum' : Tendsto (fun s => ∑ i ∈ F, 2 * Real.log (|T s i| + 2)) p atTop := by
      refine tendsto_atTop_mono (fun s => ?_) hsum
      exact Finset.sum_le_sum (fun i _ => by linarith [(hb s i).1])
    have hrt : Tendsto r p atTop :=
      OMA.aux_r p (fun s i => 2 * Real.log (|T s i| + 2)) F r hr v hsum' h
    have h3 := (h i).sub (hcr hrt i)
    rw [sub_zero] at h3
    refine h3.congr (fun s => ?_)
    ring
