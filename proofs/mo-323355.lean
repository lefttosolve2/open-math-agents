import OMAStatements.S_mo_323355
import Mathlib

open OMA.S_mo_323355

namespace OMA.P_mo_323355

private def antipode (v : Vertex) : Vertex := fun i => !(v i)

private def exponent (k : Frequency) (v : Vertex) : ℤ :=
  ∑ i, if v i then k i else 0

private lemma phase (k : Frequency) (v : Vertex) :
    (∑ i, (k i : ℝ) * point v i) = (exponent k v : ℝ) * Real.pi := by
  rw [exponent, Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  cases h : v i <;> simp [point, h]

private lemma exponent_antipode (k : Frequency) (v : Vertex) :
    exponent k (antipode v) + exponent k v = ∑ i, k i := by
  rw [exponent, exponent, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : v i <;> simp [antipode, h]

private lemma parity (k : Frequency) (eigenvalue : ℤ) (hk : ∑ i, (k i)^2 = eigenvalue) :
    (-1 : ℝ) ^ (∑ i, k i) = (-1 : ℝ) ^ eigenvalue := by
  rw [← hk]
  have hm (z : ℤ) : z % 2 = z ^ 2 % 2 := by
    rw [pow_two, Int.mul_emod]
    have h₀ := Int.emod_nonneg z (by decide : (2 : ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos z (by decide : (2 : ℤ) > 0)
    rcases (show z % 2 = 0 ∨ z % 2 = 1 by omega) with h | h <;> simp [h]
  have htwo (x y : ℤ) (h : x % 2 = y % 2) :
      (-1 : ℝ) ^ x = (-1 : ℝ) ^ y := by
    have he : Even (x - y) := Int.even_iff.mpr (by omega)
    rcases he with ⟨m, hm⟩
    have hx : x = y + (m + m) := by omega
    rw [hx, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
    have hsq : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by
      rw [← mul_zpow]
      norm_num
    rw [hsq, mul_one]
  apply htwo
  simp only [Fin.sum_univ_three]
  have h₀ := hm (k 0)
  have h₁ := hm (k 1)
  have h₂ := hm (k 2)
  omega

private lemma mode_antipode (k : Frequency) (v : Vertex) (a b : ℝ) (eigenvalue : ℤ)
    (hk : ∑ i, (k i)^2 = eigenvalue) :
    mode k a b (point (antipode v)) = (-1 : ℝ)^eigenvalue * mode k a b (point v) := by
  simp only [mode, phase, Real.cos_int_mul_pi, Real.sin_int_mul_pi, mul_zero, add_zero]
  have h := exponent_antipode k v
  rw [show exponent k (antipode v) = (∑ i, k i) - exponent k v by omega,
    zpow_sub₀ (by norm_num), parity k eigenvalue hk]
  have hsq : ((-1 : ℝ) ^ exponent k v) * ((-1 : ℝ) ^ exponent k v) = 1 := by
    rw [← mul_zpow]
    norm_num
  rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hsq]
  ring

end OMA.P_mo_323355

open OMA.P_mo_323355

theorem OMA.solution : type_of% @OMA.S_mo_323355.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    funext i
    have hi := congrFun h i
    cases hx : x i <;> cases hy : y i <;> simp_all [point, Real.pi_ne_zero]
    linarith [Real.pi_pos]
  · decide
  · rintro ⟨s, eigenvalue, a, b, hs, hl⟩
    let f (v : Vertex) := ∑ k ∈ s, mode k (a k) (b k) (point v)
    have hantipode (v : Vertex) : f (antipode v) = (-1 : ℝ)^eigenvalue * f v := by
      unfold f
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => mode_antipode k v (a k) (b k) eigenvalue (hs k hk)
    let v : Vertex := ![true, true, false]
    -- The vertices v and antipode v are positive, whereas w and antipode w have opposite labels.
    let w : Vertex := ![true, false, false]
    have hv : 0 < f v := by simpa [f, v, positiveLabel] using hl v
    have hv' : 0 < f (antipode v) := by simpa [f, v, positiveLabel, antipode] using hl (antipode v)
    have hw : 0 < f w := by simpa [f, w, positiveLabel] using hl w
    have hw' : f (antipode w) < 0 := by simpa [f, w, positiveLabel, antipode] using hl (antipode w)
    have hpos : 0 < (-1 : ℝ)^eigenvalue := pos_of_mul_pos_left (hantipode v ▸ hv') hv.le
    have hneg := mul_pos hpos hw
    linarith [hantipode w]
