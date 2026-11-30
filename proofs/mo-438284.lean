import OMAStatements.S_mo_438284

open OMA.S_mo_438284 hiding main
open Set MeasureTheory

private lemma leftMean {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hst : s ≤ 1-t) : ballMean t s = 1 := by
  have hi : {u : ℝ | -1 ≤ u ∧ u ≤ 1 ∧ s^2 + 2*s*t*u + t^2 ≤ 1} = Icc (-1) 1 := by
    ext u
    constructor
    · rintro ⟨h₁,h₂,_⟩; exact ⟨h₁,h₂⟩
    · rintro ⟨h₁,h₂⟩
      refine ⟨h₁,h₂,?_⟩
      have h : (s+t)^2 ≤ (1:ℝ)^2 := by gcongr <;> linarith
      nlinarith [mul_nonneg (mul_nonneg hs ht.le) (sub_nonneg.mpr h₂)]
  rw [ballMean, hi, Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

private lemma rightPoly {t s : ℝ} (ht : 0 < t) (ht' : t < 1) (hs : 1-t ≤ s) (hs' : s ≤ 1) :
    2*s*t*(2*ballMean t s - 1) = 1-s^2-t^2 := by
  have hsp : 0 < s := by linarith
  let k := (1-s^2-t^2)/(2*s*t)
  have hp : 0 < 2*s*t := by positivity
  have hk : k ≤ 1 := by
    apply (div_le_iff₀ hp).2
    nlinarith [mul_nonneg (show 0 ≤ s+t-1 by linarith) (show 0 ≤ s+t+1 by linarith)]
  have hl : -1 ≤ k := by
    apply (le_div_iff₀ hp).2
    nlinarith [mul_nonneg (show 0 ≤ 1-(s-t) by linarith) (show 0 ≤ 1+(s-t) by linarith)]
  have hi : {u : ℝ | -1 ≤ u ∧ u ≤ 1 ∧ s^2 + 2*s*t*u + t^2 ≤ 1} = Icc (-1) k := by
    ext u
    constructor
    · rintro ⟨h₁,_,h₃⟩; refine ⟨h₁,(le_div_iff₀ hp).2 ?_⟩; linarith only [h₃]
    · rintro ⟨h₁,h₂⟩; refine ⟨h₁,h₂.trans hk,?_⟩
      have h := (le_div_iff₀ hp).1 h₂
      nlinarith
  rw [ballMean, hi, Real.volume_real_Icc_of_le hl]
  dsimp [k]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_438284.main := by
  intro t ht ht' hf
  let F := fun s : ℝ => 2*s*t*(2*ballMean t s-1)
  have hF : DifferentiableAt ℝ F (1-t) := by dsimp [F]; fun_prop
  have h₀ : (0:ℝ) < 1-t := by linarith
  have h₁ : 1-t < 1 := by linarith
  have lmem : 1-t ∈ Icc 0 (1-t) := ⟨h₀.le,le_rfl⟩
  have rmem : 1-t ∈ Icc (1-t) 1 := ⟨le_rfl,h₁.le⟩
  have l : HasDerivWithinAt F (2*t) (Icc 0 (1-t)) (1-t) := by
    have h : HasDerivAt (fun s : ℝ => 2*s*t) (2*t) (1-t) := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id (1-t)).const_mul (2:ℝ)).mul_const t)
    apply h.hasDerivWithinAt.congr_of_mem _ lmem
    intro s hs
    norm_num [F,leftMean ht hs.1 hs.2]
  have r : HasDerivWithinAt F (-2*(1-t)) (Icc (1-t) 1) (1-t) := by
    have h : HasDerivAt (fun s : ℝ => 1-s^2-t^2) (-2*(1-t)) (1-t) := by
      have hd := ((((hasDerivAt_id (1-t)).pow 2).const_sub (1:ℝ)).sub_const (t^2))
      exact hd.congr_deriv (by norm_num)
    apply h.hasDerivWithinAt.congr_of_mem _ rmem
    exact fun s hs => rightPoly ht ht' hs.1 hs.2
  have hl := l.derivWithin (uniqueDiffOn_Icc h₀ _ lmem)
  have hr := r.derivWithin (uniqueDiffOn_Icc h₁ _ rmem)
  rw [hF.derivWithin (uniqueDiffOn_Icc h₀ _ lmem)] at hl
  rw [hF.derivWithin (uniqueDiffOn_Icc h₁ _ rmem)] at hr
  linarith
