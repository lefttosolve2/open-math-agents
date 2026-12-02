import OMAStatements.S_arxiv_2201_05204
import Mathlib

/-!
Proof of arxiv-2201.05204 (the dithering estimate). For `a ≤ b` the signs of `a + t` and `b + t`
differ exactly for `t ∈ [-b, -a)`, so `2λ · P = |clip(-a) - clip(-b)|` with
`clip u = max (-λ) (min λ u)`; since `|u - clip u| = (|u| - λ)⁺ = φ_λ(u)`, the triangle inequality
gives the bound. The case `b ≤ a` follows by symmetry.
-/

namespace OMA.P_arxiv_2201_05204

open MeasureTheory OMA.S_arxiv_2201_05204

theorem phi_eq (lam x : ℝ) : phi lam x = max (|x| - lam) 0 := by
  unfold phi; split_ifs with h
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith)]

theorem set_eq (a b : ℝ) (h : a ≤ b) :
    {t : ℝ | sgn (a + t) ≠ sgn (b + t)} = Set.Ico (-b) (-a) := by
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_Ico, sgn]
  by_cases h1 : 0 ≤ a + t <;> by_cases h2 : 0 ≤ b + t <;> simp only [h1, h2, if_true, if_false] <;>
    norm_num <;> first | (intro; linarith) | (constructor <;> linarith) | linarith | skip

theorem clip_err (lam u : ℝ) (hl : 0 < lam) :
    |u - max (-lam) (min lam u)| = max (|u| - lam) 0 := by
  rcases le_total u (-lam) with h | h
  · rw [min_eq_right (by linarith), max_eq_left h, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
  · rcases le_total u lam with h' | h'
    · rw [min_eq_right h', max_eq_right h, sub_self, abs_zero, max_eq_right]
      rcases abs_cases u with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
    · rw [min_eq_left h', max_eq_right (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith), max_eq_left (by linarith)]

theorem L_eq (lam x y : ℝ) (hl : 0 < lam) (h : y ≤ x) :
    max (min lam x - max (-lam) y) 0 = max (-lam) (min lam x) - max (-lam) (min lam y) := by
  rcases le_total x (-lam) with h1 | h1
  · rw [min_eq_right (by linarith : x ≤ lam), min_eq_right (by linarith : y ≤ lam), max_eq_left h1,
      max_eq_left (by linarith : y ≤ -lam), max_eq_right (by linarith)]; ring
  · have hx : max (-lam) (min lam x) = min lam x := max_eq_right (le_min (by linarith) h1)
    rw [hx]
    rcases le_total y (-lam) with h2 | h2
    · rw [max_eq_left h2, min_eq_right (by linarith : y ≤ lam), max_eq_left h2,
        max_eq_left (by rcases min_cases lam x with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith)]
    · rcases le_total y lam with h3 | h3
      · rw [max_eq_right h2, min_eq_right h3, max_eq_right h2,
          max_eq_left (by rcases min_cases lam x with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith)]
      · rw [max_eq_right h2, min_eq_left h3, max_eq_right (by linarith : -lam ≤ lam),
          min_eq_left (by linarith : lam ≤ x), max_eq_right (by linarith)]; ring

theorem real_ineq (lam a b : ℝ) (hl : 0 < lam) (h : a ≤ b) :
    abs (max (min lam (-a) - max (-lam) (-b)) 0 - |a - b|) ≤ max (|a| - lam) 0 + max (|b| - lam) 0 := by
  rw [L_eq lam (-a) (-b) hl (by linarith), abs_of_nonpos (by linarith : a - b ≤ 0)]
  have e1 := clip_err lam (-a) hl
  have e2 := clip_err lam (-b) hl
  rw [abs_neg] at e1 e2
  rw [← e1, ← e2]
  calc _ = |(-a - max (-lam) (min lam (-a))) - (-b - max (-lam) (min lam (-b)))| := by
          rw [← abs_neg]; congr 1; ring
    _ ≤ _ := abs_sub _ _

theorem le_case (lam : ℝ) (hl : 0 < lam) (a b : ℝ) (h : a ≤ b) :
    abs (2 * lam * (ProbabilityTheory.cond volume (Set.Icc (-lam) lam)
        {t : ℝ | sgn (a + t) ≠ sgn (b + t)}).toReal - |a - b|) ≤ phi lam a + phi lam b := by
  rw [set_eq a b h, ProbabilityTheory.cond_apply measurableSet_Icc, Real.volume_Icc]
  have hv : volume (Set.Icc (-lam) lam ∩ Set.Ico (-b) (-a)) =
      volume (Set.Icc (max (-lam) (-b)) (min lam (-a))) := by
    rw [← Set.Icc_inter_Icc]
    exact measure_congr (Filter.EventuallyEq.inter (Filter.EventuallyEq.refl _ _) Ico_ae_eq_Icc)
  rw [hv, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal', phi_eq, phi_eq]
  have : 2 * lam * ((lam - -lam)⁻¹ * max (min lam (-a) - max (-lam) (-b)) 0) =
      max (min lam (-a) - max (-lam) (-b)) 0 := by
    field_simp; ring
  rw [this]
  exact real_ineq lam a b hl h

theorem main_aux : ∀ lam : ℝ, 0 < lam → ∀ a b : ℝ,
    abs (2 * lam * (ProbabilityTheory.cond volume (Set.Icc (-lam) lam)
        {t : ℝ | sgn (a + t) ≠ sgn (b + t)}).toReal - |a - b|) ≤ phi lam a + phi lam b := by
  intro lam hl a b
  rcases le_total a b with h | h
  · exact le_case lam hl a b h
  · have := le_case lam hl b a h
    have hs : {t : ℝ | sgn (a + t) ≠ sgn (b + t)} = {t : ℝ | sgn (b + t) ≠ sgn (a + t)} := by
      ext t; simp only [Set.mem_setOf_eq]; exact ne_comm
    rw [hs, abs_sub_comm a b, add_comm (phi lam a)]
    exact this

end OMA.P_arxiv_2201_05204

open OMA.P_arxiv_2201_05204 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_05204.main := main_aux
