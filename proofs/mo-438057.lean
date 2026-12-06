import OMAStatements.S_mo_438057
import Mathlib

open OMA.S_mo_438057

lemma pmono (c x z : ℝ) (hc : 0 < c) (hx : 0 ≤ x) (h : x ≤ z) :
    profile c x ≤ profile c z := by
  have hz : 0 ≤ z := hx.trans h
  unfold profile
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ c * (z - x) * (c * (z + x) + 2 * x * z) :=
    mul_nonneg (mul_nonneg hc.le (by linarith)) (by positivity)
  nlinarith [h1]

lemma pconv (c a b s t : ℝ) (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : s + t = 1) :
    profile c (s * a + t * b) ≤ s * profile c a + t * profile c b := by
  have hp : 0 < c + 2 * a := by positivity
  have hq : 0 < c + 2 * b := by positivity
  have hd : 0 < c + 2 * (s * a + t * b) := by positivity
  have key : (s * a + t * b) ^ 2 / (c + 2 * (s * a + t * b))
      ≤ s * (a ^ 2 / (c + 2 * a)) + t * (b ^ 2 / (c + 2 * b)) := by
    rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ hp.ne' hq.ne',
      div_le_div_iff₀ hd (mul_pos hp hq)]
    have e : c + 2 * (s * a + t * b) = s * (c + 2 * a) + t * (c + 2 * b) := by
      linear_combination (-c) * hst
    rw [e]
    nlinarith [mul_nonneg (mul_nonneg hs ht)
      (sq_nonneg (a * (c + 2 * b) - b * (c + 2 * a)))]
  have e : ∀ x, profile c x = c / 2 * (x ^ 2 / (c + 2 * x)) := by
    intro x
    unfold profile
    rw [div_mul_div_comm]
  simp only [e]
  have := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ c / 2)
  nlinarith [this]

theorem OMA.solution : type_of% @OMA.S_mo_438057.main := by
  intro n A c V hc hA h0 hcv hlb
  refine ⟨⟨convex_univ, ?_⟩, ?_⟩
  · intro x _ y _ s t hs ht hst
    show profile c ‖A (s • x + t • y)‖ ≤ s * profile c ‖A x‖ + t * profile c ‖A y‖
    refine le_trans (pmono c _ _ hc (norm_nonneg _) ?_)
      (pconv c _ _ s t hc (norm_nonneg (A x)) (norm_nonneg (A y)) hs ht hst)
    rw [map_add, map_smul, map_smul]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
  · intro y
    have hV : ∀ t : ℝ, 0 < t → t ≤ 1 →
        t * ‖A y‖ ^ 2 / 2 - t ^ 2 * ‖y‖ ^ 3 / 6 ≤ V y := by
      intro t ht ht1
      have h1 := hcv.2 (Set.mem_univ y) (Set.mem_univ 0) ht.le (sub_nonneg.2 ht1)
        (by ring : t + (1 - t) = 1)
      simp only [smul_zero, add_zero, h0, smul_eq_mul, mul_zero] at h1
      have h2 := hlb (t • y)
      rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht.le] at h2
      refine le_of_mul_le_mul_left ?_ ht
      nlinarith [h1, h2]
    have hcb := hA y
    have ha : 0 ≤ ‖A y‖ := norm_nonneg _
    generalize ‖A y‖ = a at hV hcb ha ⊢
    have hW : ∀ t : ℝ, 0 < t → t ≤ 1 →
        t * a ^ 2 / 2 - t ^ 2 * a ^ 3 / (6 * c) ≤ V y := by
      intro t ht ht1
      refine le_trans ?_ (hV t ht ht1)
      have h3 : ‖y‖ ^ 3 ≤ a ^ 3 / c := by
        rw [le_div_iff₀ hc]
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
      have e : t ^ 2 * a ^ 3 / (6 * c) = t ^ 2 * (a ^ 3 / c) / 6 := by ring
      linarith
    unfold profile
    by_cases h : 3 * c ≤ 2 * a
    · have hapos : 0 < a := by linarith
      have h1 := hW (3 * c / (2 * a)) (by positivity)
        (by rw [div_le_one (by positivity)]; exact h)
      have e : 3 * c / (2 * a) * a ^ 2 / 2 - (3 * c / (2 * a)) ^ 2 * a ^ 3 / (6 * c)
          = 3 * c * a / 8 := by
        field_simp <;> ring
      rw [e] at h1
      refine le_trans ?_ h1
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hc.le ha) hc.le, mul_nonneg hc.le (sq_nonneg a)]
    · have h1 := hW 1 one_pos le_rfl
      have e : 1 * a ^ 2 / 2 - 1 ^ 2 * a ^ 3 / (6 * c) = a ^ 2 * (3 * c - a) / (6 * c) := by
        field_simp <;> ring
      rw [e] at h1
      refine le_trans ?_ h1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : 0 ≤ a ^ 3 * (5 * c - 2 * a) := mul_nonneg (pow_nonneg ha 3) (by linarith)
      nlinarith [h2]
