import OMAStatements.S_mo_221751
import Mathlib

open Matrix OMA.S_mo_221751

theorem OMA.det221751 (a b : ℝ) : (S + perturbation a b).det = a + b + a * b := by
  rw [Matrix.det_fin_two]
  simp [OMA.S_mo_221751.S, OMA.S_mo_221751.perturbation, Matrix.add_apply]
  ring

theorem OMA.res221751 (a b : ℝ) (hΔ : a + b + a * b ≠ 0) :
    residual a b = !![1 - b / (a + b + a * b), -(a / (a + b + a * b));
      -(b / (a + b + a * b)), 1 - a / (a + b + a * b)] := by
  have hinv : (S + perturbation a b)⁻¹
      = (1 / (a + b + a * b)) • !![1 + b, -1; -1, 1 + a] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_221751.S, OMA.S_mo_221751.perturbation, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  unfold OMA.S_mo_221751.residual
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_221751.S, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_221751.main := by
  constructor
  · rintro a b ⟨ha, hb, hpd⟩
    have hΔpos : 0 < a + b + a * b := by
      rw [← OMA.det221751]
      exact hpd.det_pos
    rw [OMA.res221751 a b hΔpos.ne']
    by_contra hcon
    have hle : max (max |1 - b / (a + b + a * b)| |-(a / (a + b + a * b))|)
        (max |-(b / (a + b + a * b))| |1 - a / (a + b + a * b)|) ≤ 1 / 2 := not_lt.1 hcon
    obtain ⟨h12, h34⟩ := max_le_iff.1 hle
    obtain ⟨h1, h2⟩ := max_le_iff.1 h12
    obtain ⟨h3, h4⟩ := max_le_iff.1 h34
    rw [abs_le] at h1 h4
    rw [abs_neg, abs_le] at h2 h3
    have hu : b / (a + b + a * b) = 1 / 2 := by linarith [h1.2, h3.2]
    have hv : a / (a + b + a * b) = 1 / 2 := by linarith [h4.2, h2.2]
    rw [div_eq_iff hΔpos.ne'] at hu hv
    have hab : a * b = 0 := by linarith
    rcases mul_eq_zero.1 hab with h | h
    · exact ha h
    · exact hb h
  · intro ε hε
    have hΔ : ε + ε + ε * ε ≠ 0 := by positivity
    have hw : ε / (ε + ε + ε * ε) = 1 / (2 + ε) := by
      field_simp
      ring
    have hw0 : 0 < 1 / (2 + ε) := by positivity
    have hw1 : 1 / (2 + ε) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hw2 : 1 / 2 - ε < 1 / (2 + ε) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    refine ⟨ε, ε, ⟨hε.ne', hε.ne', ?_⟩, ?_⟩
    · rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx => ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [OMA.S_mo_221751.S, OMA.S_mo_221751.perturbation]
      · have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
          by_contra h
          apply hx
          have h0 : x 0 = 0 := by
            by_contra h0
            exact h (Or.inl h0)
          have h1 : x 1 = 0 := by
            by_contra h1
            exact h (Or.inr h1)
          ext i
          fin_cases i
          · exact h0
          · exact h1
        have hq : star x ⬝ᵥ ((S + perturbation ε ε) *ᵥ x)
            = (x 0 + x 1) ^ 2 + ε * (x 0 ^ 2 + x 1 ^ 2) := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, OMA.S_mo_221751.S,
            OMA.S_mo_221751.perturbation]
          ring
        rw [hq]
        rcases hx' with h | h
        · have h5 : 0 < x 0 ^ 2 := by positivity
          nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
        · have h5 : 0 < x 1 ^ 2 := by positivity
          nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
    · rw [OMA.res221751 ε ε hΔ, hw]
      show max (max |1 - 1 / (2 + ε)| |-(1 / (2 + ε))|)
        (max |-(1 / (2 + ε))| |1 - 1 / (2 + ε)|) < 1 / 2 + ε
      refine max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)
      · rw [abs_lt]
        constructor <;> linarith
      · rw [abs_neg, abs_lt]
        constructor <;> linarith
      · rw [abs_neg, abs_lt]
        constructor <;> linarith
      · rw [abs_lt]
        constructor <;> linarith
