import OMAStatements.S_arxiv_2301_00098
import Mathlib

open OMA.S_arxiv_2301_00098

lemma a2301_pp_le (t : ℝ) : positivePart t ≤ |t| := by
  unfold positivePart; exact max_le (abs_nonneg t) (le_abs_self t)

lemma a2301_pp_nonneg (t : ℝ) : 0 ≤ positivePart t := le_max_left _ _

lemma a2301_pp_lip (u v : ℝ) : positivePart u - positivePart v ≤ |u - v| := by
  unfold positivePart
  have := abs_max_sub_max_le_abs u v 0
  rw [max_comm u 0, max_comm v 0] at this
  exact (le_abs_self _).trans this

lemma a2301_prod (u v u' v' : ℝ) :
    positivePart u * positivePart v - |u' - u| * |v'| - |u| * |v' - v| ≤
      positivePart u' * positivePart v' := by
  have h1 : (positivePart u - positivePart u') * positivePart v' ≤ |u' - u| * |v'| := by
    have a := a2301_pp_lip u u'
    rw [abs_sub_comm] at a
    rcases le_total 0 (positivePart u - positivePart u') with h | h
    · exact mul_le_mul a (a2301_pp_le v') (a2301_pp_nonneg _) (abs_nonneg _)
    · have : (positivePart u - positivePart u') * positivePart v' ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h (a2301_pp_nonneg _)
      exact this.trans (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h2 : positivePart u * (positivePart v - positivePart v') ≤ |u| * |v' - v| := by
    have a := a2301_pp_lip v v'
    rw [abs_sub_comm] at a
    rcases le_total 0 (positivePart v - positivePart v') with h | h
    · exact mul_le_mul (a2301_pp_le u) a h (abs_nonneg _)
    · have : positivePart u * (positivePart v - positivePart v') ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (a2301_pp_nonneg _) h
      exact this.trans (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have e : positivePart u * positivePart v - positivePart u' * positivePart v' =
      (positivePart u - positivePart u') * positivePart v' +
        positivePart u * (positivePart v - positivePart v') := by ring
  linarith

lemma a2301_sym (x y : ℝ) :
    x ^ 2 ≤ tetrahedronQuadratic x y + tetrahedronQuadratic y x ∧
      y ^ 2 ≤ tetrahedronQuadratic x y + tetrahedronQuadratic y x := by
  simp only [tetrahedronQuadratic, positivePart, max_def]
  rw [add_comm y x]
  constructor
  all_goals split_ifs
  all_goals nlinarith

lemma a2301_shift (m e a : ℝ) :
    tetrahedronQuadratic m e - 5 * |a| * (|m| + |e| + |a|) ≤
      tetrahedronQuadratic (m - a) (e - a) := by
  unfold tetrahedronQuadratic
  have t1 := a2301_prod m (m + e) (m - a) (m - a + (e - a))
  have t2 := a2301_prod (-m) e (-(m - a)) (e - a)
  have t3 := a2301_prod (-e) (-(m + e)) (-(e - a)) (-(m - a + (e - a)))
  have r1 : |m - a - m| = |a| := by rw [show m - a - m = -a by ring, abs_neg]
  have r2 : |m - a + (e - a) - (m + e)| = 2 * |a| := by
    rw [show m - a + (e - a) - (m + e) = -(2 * a) by ring, abs_neg, abs_mul]; norm_num
  have r3 : |-(m - a) - -m| = |a| := by rw [show -(m - a) - -m = a by ring]
  have r4 : |e - a - e| = |a| := by rw [show e - a - e = -a by ring, abs_neg]
  have r5 : |-(e - a) - -e| = |a| := by rw [show -(e - a) - -e = a by ring]
  have r6 : |-(m - a + (e - a)) - -(m + e)| = 2 * |a| := by
    rw [show -(m - a + (e - a)) - -(m + e) = 2 * a by ring, abs_mul]; norm_num
  rw [r1, r2] at t1
  rw [r3, r4, abs_neg] at t2
  rw [r5, r6, abs_neg, abs_neg] at t3
  have b1 : |m - a + (e - a)| ≤ |m| + |e| + 2 * |a| := by
    calc |m - a + (e - a)| = |m + e + -(2 * a)| := by ring_nf
      _ ≤ |m + e| + |-(2 * a)| := abs_add_le _ _
      _ ≤ |m| + |e| + 2 * |a| := by
        rw [abs_neg, abs_mul]; norm_num; exact abs_add_le m e
  have b2 : |e - a| ≤ |e| + |a| := abs_sub _ _
  have hm := abs_nonneg m
  have he := abs_nonneg e
  have ha := abs_nonneg a
  have q1 : |a| * |m - a + (e - a)| ≤ |a| * (|m| + |e| + 2 * |a|) := mul_le_mul_of_nonneg_left b1 ha
  have q2 : |a| * |e - a| ≤ |a| * (|e| + |a|) := mul_le_mul_of_nonneg_left b2 ha
  nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_00098.main := by
  intro n n'
  set a : ℝ := (n : ℝ) - n' with ha
  set s : ℝ := (n : ℝ) + n' with hs
  refine ⟨2 * (2 * |s| + 15 * |a| + 5), ?_⟩
  intro k₁ k₂ hR
  set x : ℝ := (k₁ : ℝ) with hx
  set y : ℝ := (k₁ : ℝ) + k₂ with hy
  set M := max |(k₁ : ℝ)| |(k₂ : ℝ)| with hM
  have hD : twiceSummandDegree n n' k₁ k₂ =
      (y - x) * s + twiceTetDegree x y + twiceTetDegree (y - a) (x - a) := by
    simp only [twiceSummandDegree, hx, hy, ha, hs]
    ring_nf
  have tt1 : tetrahedronQuadratic x y ≤ twiceTetDegree x y := by
    unfold twiceTetDegree; linarith [le_max_left (max 0 x) (-y), le_max_left (0 : ℝ) x]
  have tt2 : tetrahedronQuadratic (y - a) (x - a) ≤ twiceTetDegree (y - a) (x - a) := by
    unfold twiceTetDegree
    linarith [le_max_left (max 0 (y - a)) (-(x - a)), le_max_left (0 : ℝ) (y - a)]
  have hsh := a2301_shift y x a
  have hsy := a2301_sym x y
  set W := max |x| |y| with hW
  have hxW : |x| ≤ W := le_max_left _ _
  have hyW : |y| ≤ W := le_max_right _ _
  have hW2 : W ^ 2 ≤ tetrahedronQuadratic x y + tetrahedronQuadratic y x := by
    rcases le_total |x| |y| with h | h
    · rw [hW, max_eq_right h, sq_abs]; exact hsy.2
    · rw [hW, max_eq_left h, sq_abs]; exact hsy.1
  have hk1 : |(k₁ : ℝ)| ≤ W := hxW
  have hk2 : |(k₂ : ℝ)| ≤ 2 * W := by
    have : (k₂ : ℝ) = y - x := by rw [hy, hx]; ring
    rw [this]
    calc |y - x| ≤ |y| + |x| := abs_sub _ _
      _ ≤ 2 * W := by linarith
  have hMW : M ≤ 2 * W := by
    rw [hM]; exact max_le (by linarith [abs_nonneg x]) hk2
  have hWa : 2 * |s| + 15 * |a| + 5 ≤ W := by linarith
  have hsx : -(|s| * (2 * W)) ≤ (y - x) * s := by
    have : |(y - x) * s| ≤ 2 * W * |s| := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg s)
      calc |y - x| ≤ |y| + |x| := abs_sub _ _
        _ ≤ 2 * W := by linarith
    have := neg_abs_le ((y - x) * s)
    nlinarith
  rw [hD]
  have hs0 := abs_nonneg s
  have ha0 := abs_nonneg a
  have hcross : |a| * (|y| + |x| + |a|) ≤ |a| * (2 * W + |a|) :=
    mul_le_mul_of_nonneg_left (by linarith) ha0
  have hfin : (2 * |s| + 10 * |a| + 4) * W + 5 * |a| * |a| ≤ W * W := by
    have h1 : (2 * |s| + 15 * |a| + 5) * W ≤ W * W :=
      mul_le_mul_of_nonneg_right hWa (by linarith)
    have h2 : |a| * |a| ≤ |a| * W := mul_le_mul_of_nonneg_left (by linarith) ha0
    nlinarith
  nlinarith
