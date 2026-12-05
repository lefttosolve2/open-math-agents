import OMAStatements.S_arxiv_2302_14588
import Mathlib

theorem OMA.X_arxiv_2302_14588_key (lam Mr d fx fy a b : ℝ) (hlam : 0 < lam) (hM : 0 ≤ Mr)
    (hd : 0 ≤ d) (hL : |fx - fy| ≤ Mr * d) (hx : fx < a) (hy : fy < b) :
    |a - b| ≤ ((lam + 1) * Mr + lam + 2) * (d + |fx + (fx - a) / lam - b|) := by
  set t := (a - fx) / lam with ht
  have hs : a - fx = lam * t := by rw [ht]; field_simp
  have htp : 0 < t := div_pos (by linarith) hlam
  have he : fx + (fx - a) / lam - b = fx - t - b := by rw [ht]; ring
  rw [he]
  set e := fx - t - b
  have h1 : fx - fy ≤ Mr * d := (abs_le.mp hL).2
  have hel : -|e| ≤ e := neg_abs_le e
  have heu : e ≤ |e| := le_abs_self e
  have ht2 : t ≤ Mr * d + |e| := by linarith
  have ht3 : lam * t ≤ lam * (Mr * d + |e|) := mul_le_mul_of_nonneg_left ht2 hlam.le
  have hab : a - b = lam * t + t + e := by linarith
  have hlt : 0 < lam * t := mul_pos hlam htp
  have hA : 0 ≤ (lam + 1) * Mr := mul_nonneg (by linarith) hM
  have p1 := mul_nonneg hA hd
  have p2 := mul_nonneg hA (abs_nonneg e)
  have p3 := mul_nonneg (show (0:ℝ) ≤ lam + 2 by linarith) hd
  have p4 := mul_nonneg (show (0:ℝ) ≤ lam + 1 by linarith) (abs_nonneg e)
  have hexp : ((lam + 1) * Mr + lam + 2) * (d + |e|) = (lam + 1) * Mr * d + (lam + 1) * Mr * |e|
      + (lam + 2) * d + (lam + 2) * |e| := by ring
  rw [abs_le, hexp]
  constructor
  · nlinarith
  · nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14588.main := by
  intro lam hlam M
  set K : ℝ := (lam + 1) * (M : ℝ) + lam + 2 with hK
  have hKp : 0 ≤ K := by rw [hK]; positivity
  refine ⟨1 + 2 * K, by positivity, ?_⟩
  intro n f hf x y a b hx hy
  unfold OMA.S_arxiv_2302_14588.separation
  have hd : 0 ≤ dist x y := dist_nonneg
  have hL : |f x - f y| ≤ (M : ℝ) * dist x y := by
    have := hf.dist_le_mul x y
    rwa [Real.dist_eq] at this
  have key := OMA.X_arxiv_2302_14588_key lam M (dist x y) (f x) (f y) a b hlam M.2 hd hL hx hy
  rw [← hK] at key
  set e := f x + (f x - a) / lam - b
  have hdq : |dist x y| ≤ Real.sqrt (dist x y ^ 2 + e ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg e])
  have heq : |e| ≤ Real.sqrt (dist x y ^ 2 + e ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (dist x y)])
  rw [abs_of_nonneg hd] at hdq
  calc Real.sqrt (dist x y ^ 2 + (a - b) ^ 2)
      ≤ Real.sqrt ((dist x y + |a - b|) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [abs_nonneg (a - b), sq_abs (a - b)])
    _ = dist x y + |a - b| := Real.sqrt_sq (by positivity)
    _ ≤ (1 + 2 * K) * Real.sqrt (dist x y ^ 2 + e ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add hdq heq) hKp]
