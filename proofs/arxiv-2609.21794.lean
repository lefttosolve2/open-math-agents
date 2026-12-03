import OMAStatements.S_arxiv_2609_21794

/-!
Concave-section area estimate, whole formal target arxiv-2609.21794.

Source: Antoine Henrot, Idriss Mazari-Fouquer, Yannick Privat, Dominik
Stantejsky, "Shape optimisation of the first solenoidal Maxwell eigenvalue",
arXiv:2609.21794v1, proof of Theorem 1.5, equation (2.12),
https://doi.org/10.48550/arXiv.2609.21794.
Preprint; refereed journal publication not verified.
Canonical statement: @Genbox, PR #174536.
Uses: #174536 (statement only).

The Lean argument is written here: concavity supplies an affine lower bound
on each side of t; integrate these two bounds and add the adjacent intervals.
This implements the standard triangle-area argument, independently of any
external Lean proof. It proves the selected continuous one-dimensional estimate,
not the paper's conjecture about optimal Maxwell domains.
-/

open MeasureTheory intervalIntegral Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_21794.main := by
  intro f t hf hc ht ht1 hf0 hf1
  have htm : t ∈ Icc (0 : ℝ) 1 := ⟨ht.le, ht1.le⟩
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have htden : 0 < 1 - t := sub_pos.mpr ht1
  have hleft : ∀ x ∈ Icc (0 : ℝ) t, x / t * f t ≤ f x := by
    intro x hx
    have hw : 0 ≤ 1 - x / t := sub_nonneg.mpr ((div_le_iff₀ ht).2 (by linarith [hx.2]))
    have hw' : 0 ≤ x / t := div_nonneg hx.1 ht.le
    have h := hc.2 hzero htm hw hw' (by ring)
    have he : (1 - x / t) • (0 : ℝ) + (x / t) • t = x := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ x (ne_of_gt ht)
    rw [he] at h
    simp only [smul_eq_mul] at h
    linarith [mul_nonneg hw hf0]
  have hright : ∀ x ∈ Icc t (1 : ℝ), (1 - x) / (1 - t) * f t ≤ f x := by
    intro x hx
    have hw : 0 ≤ (1 - x) / (1 - t) := div_nonneg (sub_nonneg.mpr hx.2) htden.le
    have hw' : 0 ≤ (x - t) / (1 - t) := div_nonneg (sub_nonneg.mpr hx.1) htden.le
    have hs : (1 - x) / (1 - t) + (x - t) / (1 - t) = 1 := by
      field_simp
      ring
    have h := hc.2 htm hone hw hw' hs
    have he : ((1 - x) / (1 - t)) • t + ((x - t) / (1 - t)) • (1 : ℝ) = x := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [he] at h
    simp only [smul_eq_mul] at h
    linarith [mul_nonneg hw' hf1]
  have hiL : IntervalIntegrable (fun x : ℝ => x / t * f t) volume 0 t :=
    ((continuous_id.div_const t).mul_const (f t)).intervalIntegrable _ _
  have hiR : IntervalIntegrable (fun x : ℝ => (1 - x) / (1 - t) * f t) volume t 1 :=
    (((continuous_const.sub continuous_id).div_const (1 - t)).mul_const (f t)).intervalIntegrable _ _
  have hL := intervalIntegral.integral_mono_on ht.le hiL (hf.intervalIntegrable 0 t) hleft
  have hR := intervalIntegral.integral_mono_on ht1.le hiR (hf.intervalIntegrable t 1) hright
  have eL : (∫ x in (0 : ℝ)..t, x / t * f t) = t * f t / 2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_id]
    field_simp [ne_of_gt ht]
    ring
  have eR : (∫ x in t..(1 : ℝ), (1 - x) / (1 - t) * f t) = (1 - t) * f t / 2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
      intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun x : ℝ => x)
        intervalIntegrable_const (continuous_id.intervalIntegrable t 1),
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    field_simp [ne_of_gt htden]
    ring
  rw [eL] at hL
  rw [eR] at hR
  have hsum : (∫ x in (0 : ℝ)..t, f x) + (∫ x in t..(1 : ℝ), f x) =
      ∫ x in (0 : ℝ)..1, f x :=
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 t) (hf.intervalIntegrable t 1)
  nlinarith
