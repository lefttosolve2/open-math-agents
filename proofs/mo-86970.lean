import OMAStatements.S_mo_86970
import Mathlib

open MeasureTheory OMA.S_mo_86970 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86970.main) := by
  intro H
  set g : (Fin 2 → ℝ) → ℝ := fun x => Real.sqrt (x 0 * x 1) with hg
  have hpos : ∀ x ∈ positiveOrthant 2, 0 < g x := by
    intro x hx
    exact Real.sqrt_pos.mpr (mul_pos (hx 0) (hx 1))
  have hhom : ∀ (t : ℝ), 0 < t → ∀ x ∈ positiveOrthant 2, g (t • x) = t * g x := by
    intro t ht x hx
    simp only [hg, Pi.smul_apply, smul_eq_mul]
    rw [show t * x 0 * (t * x 1) = t ^ 2 * (x 0 * x 1) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  have hconv : Convex ℝ (positiveOrthant 2) := by
    intro x hx y hy a b ha hb hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx i; have := hy i
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_pos ha' (hx i), mul_nonneg hb (hy i).le]
    · subst ha'; simp at hab; subst hab; simpa using hy i
  have hcc : ConcaveOn ℝ (positiveOrthant 2) g := by
    refine ⟨hconv, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [hg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx0 := hx 0; have hx1 := hx 1; have hy0 := hy 0; have hy1 := hy 1
    rw [Real.sqrt_mul hx0.le, Real.sqrt_mul hy0.le]
    set α := Real.sqrt (x 0); set β := Real.sqrt (x 1)
    set γ := Real.sqrt (y 0); set δ := Real.sqrt (y 1)
    have e1 : x 0 = α ^ 2 := (Real.sq_sqrt hx0.le).symm
    have e2 : x 1 = β ^ 2 := (Real.sq_sqrt hx1.le).symm
    have e3 : y 0 = γ ^ 2 := (Real.sq_sqrt hy0.le).symm
    have e4 : y 1 = δ ^ 2 := (Real.sq_sqrt hy1.le).symm
    have hα : 0 ≤ α := Real.sqrt_nonneg _
    have hβ : 0 ≤ β := Real.sqrt_nonneg _
    have hγ : 0 ≤ γ := Real.sqrt_nonneg _
    have hδ : 0 ≤ δ := Real.sqrt_nonneg _
    have hl : 0 ≤ a * (α * β) + b * (γ * δ) := by positivity
    rw [← Real.sqrt_sq hl]
    apply Real.sqrt_le_sqrt
    rw [e1, e2, e3, e4]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (α * δ - γ * β))]
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) g (positiveOrthant 2) := by
    apply ContDiffOn.sqrt
    · exact ((contDiff_apply ℝ ℝ (0 : Fin 2)).mul (contDiff_apply ℝ ℝ (1 : Fin 2))).contDiffOn
    · intro x hx
      exact (mul_pos (hx 0) (hx 1)).ne'
  let a : positiveOrthant 2 := ⟨![1, 1], by intro i; fin_cases i <;> simp⟩
  let b : positiveOrthant 2 := ⟨![2, 1 / 2], by intro i; fin_cases i <;> norm_num⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg (fun z : positiveOrthant 2 => z.val 0) h
    norm_num [a, b] at this
  have hmom : ∀ (k : ℕ) (p : positiveOrthant 2),
      moment 2 k g (Measure.dirac a) p = moment 2 k g (Measure.dirac b) p := by
    intro k p
    unfold moment
    rw [integral_dirac, integral_dirac]
    have : g (fun i => b.val i * p.val i) = g (fun i => a.val i * p.val i) := by
      simp only [hg, a, b]
      congr 1
      norm_num
      ring
    rw [this]
  have := H 2 (by norm_num) g hpos hhom hcc hsmooth (Measure.dirac a) (Measure.dirac b) hmom
  have h2 := congrArg (fun m : Measure (positiveOrthant 2) => m {a}) this
  rw [Measure.dirac_apply_of_mem (Set.mem_singleton a), Measure.dirac_apply] at h2
  simp [Set.indicator, Ne.symm hab] at h2
