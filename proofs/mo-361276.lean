import OMAStatements.S_mo_361276
import Mathlib

namespace OMA.X_mo_361276

open Set

theorem result : type_of% @OMA.S_mo_361276.main := by
  intro n _
  let P (b : ℝ) := b^n * (b-1)
  have hP : Continuous P := by unfold P; fun_prop
  have h1 : P 1 ≤ 1 := by simp [P]
  have h2 : 1 ≤ P 2 := by
    norm_num [P]
    exact one_le_pow₀ (by norm_num)
  obtain ⟨b, hb, hP1⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    hP.continuousOn (show (1 : ℝ) ∈ Icc (P 1) (P 2) from ⟨h1, h2⟩)
  have hb₀ : 0 < b := zero_lt_one.trans_le hb.1
  have hpoly : b^(n+1) - b^n - 1 = 0 := by
    rw [pow_succ]
    change b^n * (b-1) = 1 at hP1
    linarith only [hP1]
  have hpow : b-1 = (1/b)^n := by
    rw [div_pow, one_pow, eq_div_iff (pow_ne_zero _ hb₀.ne')]
    exact mul_comm _ _ |>.trans hP1
  let a := b^(1-b)
  have ha : 0 < a := Real.rpow_pos_of_pos hb₀ _
  have hab : a = b / b^b := by
    rw [show a = b ^ (1-b) by rfl, Real.rpow_sub hb₀, Real.rpow_one]
  have hb_inv : b*(1/b) = 1 := by field_simp
  have hib : (1/b)*b = 1 := by rwa [mul_comm]
  have hg (y : ℝ) (hy : 0 < y) : (y/a)^(1/b) = b*(y/b)^(1/b) := by
    have he : y/a = (y/b)*b^b := by
      rw [hab]
      field_simp
    rw [he, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hb₀.le,
      hb_inv, Real.rpow_one, mul_comm]
  have hiter (k : ℕ) (x : ℝ) (hx : 0 < x) :
      (fun y : ℝ => (y/a)^(1/b))^[k] x = b*(x/b)^((1/b)^k) := by
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, Real.rpow_one]
      field_simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hg _ (by positivity)]
      have hc : b * (x/b)^((1/b)^k) / b = (x/b)^((1/b)^k) := by field_simp
      rw [hc, ← Real.rpow_mul (by positivity : 0 ≤ x/b), pow_succ]
  refine ⟨a,b,ha,hb₀,hpoly,?_,?_,?_⟩
  · intro x hx
    rw [mul_div_cancel_left₀ _ ha.ne', ← Real.rpow_mul hx.le, hb_inv, Real.rpow_one]
  · intro y hy
    rw [← Real.rpow_mul (by positivity : 0 ≤ y/a), hib, Real.rpow_one]
    field_simp
  · intro x hx
    rw [hiter n x hx, ← hpow, Real.div_rpow hx.le hb₀.le]
    have he : a*(b*x^(b-1)) = b*(x^(b-1)/b^(b-1)) := by
      dsimp only [a]
      rw [show 1-b = -(b-1) by ring, Real.rpow_neg hb₀.le]
      ring
    rw [← he]
    exact (Real.hasDerivAt_rpow_const (p := b) (Or.inl hx.ne')).const_mul a

end OMA.X_mo_361276

theorem OMA.solution : type_of% @OMA.S_mo_361276.main := OMA.X_mo_361276.result
