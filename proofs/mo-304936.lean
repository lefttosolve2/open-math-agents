import OMAStatements.S_mo_304936
import Mathlib

theorem OMA.b304_const (σ : ℝ) (Ω : Set ℝ) (T k : ℝ) :
    OMA.S_mo_304936.Bound σ Ω T (fun _ _ => k) |k| := by
  refine ⟨abs_nonneg _, fun _ _ _ _ => le_rfl, fun t _ s _ x _ y _ => ?_⟩
  simp only [sub_self, abs_zero]
  apply mul_nonneg (abs_nonneg _)
  apply add_nonneg <;> exact Real.rpow_nonneg (abs_nonneg _) _

theorem OMA.b304_op0 (x : ℝ) :
    OMA.S_mo_304936.op 1 ∅ (fun _ _ => -1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 0)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ _ => 0) (1/2) x = 0 := by
  simp [OMA.S_mo_304936.op]

theorem OMA.b304_opα (x α : ℝ) (hα : 0 ≤ α) :
    OMA.S_mo_304936.op 1 ∅ (fun _ _ => -1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 0)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ _ => α) (1/2) x = 1 - Real.exp (α / 2) := by
  simp only [OMA.S_mo_304936.op, zero_mul, zero_add]
  have hc : ∀ s ∈ Set.uIcc (0:ℝ) (1/2), (-1:ℝ) * 1 * |α| *
      OMA.S_mo_304936.kernel 1 ∅ (fun _ _ => -1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 0)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => α) (1/2) x s = -α * Real.exp (α * (1/2 - s)) := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num)] at hs
    have h1 : (1/2:ℝ) ∈ Set.Icc s 1 := ⟨hs.2, by norm_num⟩
    have hi : (Set.Icc s 1).indicator (fun _ => (1:ℝ)) (1/2) = 1 := Set.indicator_of_mem h1 _
    simp only [OMA.S_mo_304936.kernel, hi, abs_of_nonneg hα]
    simp
    ring_nf
    simp
  rw [intervalIntegral.integral_congr hc]
  have hd : ∀ s ∈ Set.uIcc (0:ℝ) (1/2), HasDerivAt (fun s => Real.exp (α * (1/2 - s)))
      (-α * Real.exp (α * (1/2 - s))) s := by
    intro s _
    have := ((hasDerivAt_id' s).const_sub (1/2:ℝ)).const_mul α |>.exp
    convert this using 1
    simp; ring_nf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp; ring_nf
  · apply Continuous.intervalIntegrable; fun_prop

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304936.main) := by
  intro h
  have hσ : (1/2:ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hcoef : ∀ v ∈ [(fun _ _ => -1 : ℝ → ℝ → ℝ), (fun _ _ => 1), (fun _ _ => 1), (fun _ _ => 0),
      (fun _ _ => 0), (fun _ _ => 0)], ∃ M, OMA.S_mo_304936.Bound (1/2) (closure (Set.Ioo 0 1)) 1 v M := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, OMA.b304_const _ _ _ _⟩
  have hc : ∃ m > 0, ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ x ∈ closure (Set.Ioo (0:ℝ) 1),
      m ≤ (fun _ _ => (1:ℝ) : ℝ → ℝ → ℝ) t x := ⟨1, one_pos, fun _ _ _ _ => le_rfl⟩
  have hA : ∃ M, OMA.S_mo_304936.Bound (1/2) (closure (Set.Ioo 0 1)) 1
      (fun _ => (fun _ => (0:ℝ) : ℝ → ℝ)) M := ⟨_, OMA.b304_const _ _ _ 0⟩
  obtain ⟨L, hL0, hL⟩ := (h (1/2) 1 (Set.Ioo 0 1) ∅ _ _ _ _ _ _ _ hσ one_pos isOpen_Ioo
    (Metric.isBounded_Ioo 0 1) (Set.empty_subset _) hcoef hc hA).2
  set α : ℝ := 8 * (L + 1) with hαdef
  have hα : 0 ≤ α := by positivity
  have hdiff : OMA.S_mo_304936.Bound (1/2) (Set.Ioo 0 1) 1
      (fun t x => (fun _ _ => α : ℝ → ℝ → ℝ) t x - (fun _ _ => (0:ℝ) : ℝ → ℝ → ℝ) t x) α := by
    have := OMA.b304_const (1/2) (Set.Ioo 0 1) 1 α
    rw [abs_of_nonneg hα] at this
    simpa using this
  obtain ⟨_, h1, _⟩ := hL (fun _ _ => α) (fun _ _ => 0) ⟨_, OMA.b304_const _ _ _ α⟩
    ⟨_, OMA.b304_const _ _ _ 0⟩ α hdiff
  have hm : (1/2:ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have key := h1 (1/2) hm (1/2) hm
  simp only at key
  rw [OMA.b304_opα _ _ hα, OMA.b304_op0, sub_zero] at key
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ α / 2 by positivity)
  rw [abs_of_nonpos (by linarith [sq_nonneg (α/2)])] at key
  nlinarith
