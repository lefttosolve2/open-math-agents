import OMAStatements.S_mo_515498
import Mathlib

theorem core515 (p q r w h x : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (e1 : x + w - p ^ 2 = 2 * p * q) (e2 : w - r ^ 2 - x = 2 * q * r)
    (e4 : 2 * h - p ^ 2 - r ^ 2 = 2 * p * r)
    (e5 : x ^ 2 + (h - q ^ 2) ^ 2 = (q ^ 2) ^ 2)
    (e3 : (x - w + p ^ 2) ^ 2 + (2 * h - p ^ 2 - q ^ 2) ^ 2 = (p ^ 2 + q ^ 2) ^ 2) :
    (2 * (w - p ^ 2)) ^ 2 + (2 * (h - p ^ 2)) ^ 2 = (2 * h) ^ 2 := by
  have hw : w = (p ^ 2 + r ^ 2 + 2 * q * (p + r)) / 2 := by linarith
  have hx : x = (p ^ 2 - r ^ 2 + 2 * p * q - 2 * q * r) / 2 := by linarith
  have hh : h = (p + r) ^ 2 / 2 := by linarith
  subst hw hx hh
  have k5 : (p + r + 2 * q) * (4 * p * q * r - (p + r) * (p ^ 2 + r ^ 2)) = 0 := by
    linear_combination (-2 : ℝ) * e5
  have hq' : 4 * p * q * r = (p + r) * (p ^ 2 + r ^ 2) := by
    rcases mul_eq_zero.1 k5 with h | h
    · nlinarith
    · linarith
  have kH : (p + r) ^ 2 * ((p ^ 2 + r ^ 2) ^ 2 * (r ^ 2 - 2 * p * r - p ^ 2)
      + 8 * p * r ^ 2 * (r - p) * (p ^ 2 + r ^ 2) + 16 * p ^ 2 * r ^ 4) = 0 := by
    linear_combination 8 * p ^ 2 * r ^ 2 * e3 - ((r ^ 2 - 2 * p * r - p ^ 2) *
      (4 * p * q * r + (p + r) * (p ^ 2 + r ^ 2)) + 8 * p * r ^ 2 * (r - p) * (r + p)) * hq'
  have hH : (p ^ 2 + r ^ 2) ^ 2 * (r ^ 2 - 2 * p * r - p ^ 2)
      + 8 * p * r ^ 2 * (r - p) * (p ^ 2 + r ^ 2) + 16 * p ^ 2 * r ^ 4 = 0 := by
    rcases mul_eq_zero.1 kH with h | h
    · nlinarith
    · exact h
  have kG : (4 * p ^ 2 * r ^ 2) * ((r ^ 2 - p ^ 2 + 2 * q * (p + r)) ^ 2
      - 4 * p ^ 2 * r * (2 * p + r)) = 0 := by
    linear_combination (-(p ^ 2 - 2 * p * r - r ^ 2)) * hH + (p + r) * (2 * p * r *
      (r ^ 2 - p ^ 2 + 2 * q * (p + r)) + (p + r) * (p ^ 3 - p ^ 2 * r + 3 * p * r ^ 2 + r ^ 3)) * hq'
  have hG : (r ^ 2 - p ^ 2 + 2 * q * (p + r)) ^ 2 - 4 * p ^ 2 * r * (2 * p + r) = 0 := by
    rcases mul_eq_zero.1 kG with h | h
    · have : 0 < 4 * p ^ 2 * r ^ 2 := by positivity
      linarith
    · exact h
  linear_combination hG

theorem sq_of_sqrt515 {S v : ℝ} (h : √S = v) (hS : 0 ≤ S) : S = v ^ 2 := by
  rw [← h, Real.sq_sqrt hS]

theorem pos_eq515 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ^ 2 = v ^ 2) : u = v :=
  (pow_left_inj₀ hu hv two_ne_zero).1 h

theorem OMA.solution : type_of% @OMA.S_mo_515498.main := by
  intro w h a b c x ha hb hc hah hch hx1 hx2 d1 d2 d3 d4 d5
  obtain ⟨p, hp, rfl⟩ : ∃ p, 0 < p ∧ a = p ^ 2 := ⟨√a, Real.sqrt_pos.2 ha, (Real.sq_sqrt ha.le).symm⟩
  obtain ⟨q, hq, rfl⟩ : ∃ q, 0 < q ∧ b = q ^ 2 := ⟨√b, Real.sqrt_pos.2 hb, (Real.sq_sqrt hb.le).symm⟩
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ c = r ^ 2 := ⟨√c, Real.sqrt_pos.2 hc, (Real.sq_sqrt hc.le).symm⟩
  rw [EuclideanSpace.dist_eq] at d1 d2 d3 d4 d5 ⊢
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, PiLp.zero_apply, Pi.zero_apply, sub_zero] at d1 d2 d3 d4 d5 ⊢
  have f1 := sq_of_sqrt515 d1 (by positivity)
  have f2 := sq_of_sqrt515 d2 (by positivity)
  have f3 := sq_of_sqrt515 d3 (by positivity)
  have f4 := sq_of_sqrt515 d4 (by positivity)
  have f5 := sq_of_sqrt515 d5 (by positivity)
  have e1 : x + w - p ^ 2 = 2 * p * q :=
    pos_eq515 (by linarith) (by positivity) (by linear_combination f1)
  have e2 : w - r ^ 2 - x = 2 * q * r :=
    pos_eq515 (by linarith) (by positivity) (by linear_combination f2)
  have e4 : 2 * h - p ^ 2 - r ^ 2 = 2 * p * r :=
    pos_eq515 (by linarith) (by positivity) (by linear_combination f4)
  have e5 : x ^ 2 + (h - q ^ 2) ^ 2 = (q ^ 2) ^ 2 := by linear_combination f5
  have e3 : (x - w + p ^ 2) ^ 2 + (2 * h - p ^ 2 - q ^ 2) ^ 2 = (p ^ 2 + q ^ 2) ^ 2 := by
    linear_combination f3
  have key := core515 p q r w h x hp hq hr e1 e2 e4 e5 e3
  have h2 : 0 ≤ 2 * h := by nlinarith
  rw [← Real.sqrt_sq h2]
  congr 1
  linear_combination key
