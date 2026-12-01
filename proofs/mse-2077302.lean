import OMAStatements.S_mse_2077302
import Mathlib

open OMA.S_mse_2077302 MeasureTheory

private noncomputable def xs (w : ℝ) : Option ℝ := some (if w = 1 then 1 else 2)
private noncomputable def ys (v : ℝ) : Option ℝ := if v = 3 then some 0 else none

private lemma fx (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 2) :
    FeasibleX 3 5 1 ys w := by
  refine ⟨2, by norm_num, 3, ⟨by norm_num, le_rfl⟩, 0, by simp [ys], by norm_num, ?_⟩
  linarith [hw.2]

private lemma fy (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 3) :
    FeasibleY 2 5 1 xs v ↔ v = 3 := by
  constructor
  · rintro ⟨y, hy, w, hw, x, hx, hl, hu⟩
    have hx' : x ≤ 2 := by
      by_cases e : w = 1 <;> simp [xs, e] at hx <;> linarith
    linarith [hv.2]
  · rintro rfl
    exact ⟨0, le_rfl, 0, ⟨le_rfl, by norm_num⟩, 2, by norm_num [xs], by norm_num, by norm_num⟩

private lemma gs_zero (x w : ℝ) : Gs 3 5 1 ys x w = 0 := by
  unfold Gs
  have hae : ∀ᵐ v : ℝ ∂volume, v ≠ 3 := by
    rw [MeasureTheory.ae_iff]
    simp
  have he := intervalIntegral.integral_congr_ae (a := (0 : ℝ)) (b := 3)
    (μ := volume) (g := fun _ => (0 : ℝ)) (f := fun v =>
      match ys v with
      | none => 0
      | some yv => if 0 ≤ v + x - 5 - yv then max (yv + 5 - 1 - x - w) 0 else 0)
    (hae.mono fun v hv _ => by simp [ys, hv])
  rw [he, intervalIntegral.integral_zero, mul_zero]

private lemma gc_zero (y v : ℝ) (hy : 0 ≤ y) (hv : v ≤ 3) : Gc 2 5 1 xs y v = 0 := by
  unfold Gc
  have he := intervalIntegral.integral_congr_ae (a := (0 : ℝ)) (b := 2)
    (μ := volume) (g := fun _ => (0 : ℝ)) (f := fun w =>
      match xs w with
      | none => 0
      | some xw => if 0 ≤ y + 5 - 1 - xw - w then max (xw + v - 5 - y) 0 else 0)
    (Filter.Eventually.of_forall fun w _ => by
      have h : (if w = 1 then (1 : ℝ) else 2) + v - 5 - y ≤ 0 := by
        split <;> linarith
      simp [xs, max_eq_right h])
  rw [he, intervalIntegral.integral_zero, mul_zero]

private lemma sol : IsSolution 3 2 5 1 xs ys := by
  constructor
  · intro w hw
    constructor
    · intro hf
      exact (hf (fx w hw)).elim
    · intro _
      refine ⟨if w = 1 then 1 else 2, by split <;> norm_num, rfl, ?_⟩
      intro x hx
      simp only [gs_zero, le_refl]
  · intro v hv
    constructor
    · intro hf
      have hn : v ≠ 3 := fun e => hf ((fy v hv).2 e)
      simp [ys, hn]
    · intro hf
      have e := (fy v hv).1 hf
      refine ⟨0, le_rfl, by simp [ys, e], ?_⟩
      intro y hy
      rw [gc_zero y v hy hv.2, gc_zero 0 v le_rfl hv.2]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2077302.main) := by
  intro h
  obtain ⟨a, b, c, d, hx, _⟩ := h 3 2 5 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) xs ys sol
  have h0 := hx 0 (by constructor <;> norm_num) 2 (by norm_num [xs])
  have h1 := hx 1 (by constructor <;> norm_num) 1 (by norm_num [xs])
  have h2 := hx 2 (by constructor <;> norm_num) 2 (by norm_num [xs])
  rcases max_choice (c - d * 0) (0 : ℝ) with e | e <;> rw [e] at h0
  · rcases max_choice (c - d * 1) (0 : ℝ) with e | e <;> rw [e] at h1
    · rcases max_choice (c - d * 2) (0 : ℝ) with e | e <;> rw [e] at h2 <;> linarith
    · norm_num at h1
  · norm_num at h0