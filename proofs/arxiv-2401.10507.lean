import OMAStatements.S_arxiv_2401_10507
import Mathlib

open OMA.S_arxiv_2401_10507

namespace OMA.P_arxiv_2401_10507

theorem norm_smul_sq {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖c • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

end OMA.P_arxiv_2401_10507

open OMA.P_arxiv_2401_10507 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_10507.main := by
  intro n
  refine ⟨fun x => ?_, fun y hy hne => ?_, fun x t ht1 ht2 => ?_⟩
  · set r := ‖x‖ ^ 2 with hr
    have hr0 : 0 ≤ r := by positivity
    have h4 : (4 + r) ≠ 0 := by positivity
    refine ⟨?_, ⟨4 / (4 + r), by positivity, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [P]
      rw [norm_smul_sq, ← hr]
      field_simp
      ring
    · rw [div_le_one (by positivity)]; linarith
    · simp only [P, ← hr]
      refine Prod.ext ?_ ?_
      · simp only; field_simp; ring
      · simp
    · intro h
      have := congrArg Prod.fst h
      simp only [P, ← hr] at this
      field_simp at this
      linarith
    · intro s hs hne
      simp only [smul_zero, add_zero, norm_smul_sq, ← hr] at hs hne ⊢
      have hs' : s * (4 * s - 4 + s * r) = 0 := by linear_combination hs
      rcases mul_eq_zero.mp hs' with h0 | h1
      · subst h0
        exfalso; apply hne
        refine Prod.ext ?_ ?_ <;> simp
      · have hsv : s = 4 / (4 + r) := by
          field_simp; linarith
        subst hsv
        simp only [P, ← hr]
        refine Prod.ext ?_ ?_
        · simp only; field_simp; ring
        · rfl
    · simp only [sigma, P, ← hr, smul_smul]
      have : 2 / (1 + (4 - r) / (4 + r)) * (4 / (4 + r)) = 1 := by
        field_simp; ring
      rw [this, one_smul]
  · obtain ⟨y1, y2⟩ := y
    simp only at hy
    have hy1 : 1 + y1 ≠ 0 := by
      intro h
      have hy1' : y1 = -1 := by linarith
      apply hne
      have : ‖y2‖ ^ 2 = 0 := by rw [hy1'] at hy; linarith
      have : y2 = 0 := by simpa using this
      rw [hy1', this]
    refine ⟨⟨2 / (1 + y1), ?_⟩, ?_⟩
    · refine Prod.ext ?_ ?_
      · simp only; field_simp; ring
      · simp [sigma]
    · have hn : ‖(2 / (1 + y1)) • y2‖ ^ 2 = 4 * (1 - y1) / (1 + y1) := by
        rw [norm_smul_sq]
        have : ‖y2‖ ^ 2 = 1 - y1 ^ 2 := by linarith
        rw [this]
        field_simp
        ring
      simp only [P, sigma]
      rw [hn]
      refine Prod.ext ?_ ?_
      · simp only; field_simp; ring
      · simp only [smul_smul]
        have : 4 / (4 + 4 * (1 - y1) / (1 + y1)) * (2 / (1 + y1)) = 1 := by
          field_simp; ring
        rw [this, one_smul]
  · simp only [P]
    have h4 : 0 < 4 + ‖x‖ ^ 2 := by positivity
    have ht : 0 < 1 + t := by linarith
    rw [div_le_iff₀ h4, div_le_iff₀ ht]
    constructor <;> intro h <;> nlinarith
