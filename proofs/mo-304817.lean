import OMAStatements.S_mo_304817
open OMA.S_mo_304817
open scoped BigOperators
namespace OMAAux_S_mo_304817

theorem main_aux : ¬ (∀ (n : ℕ) (x : Fin n → ℝ) (r : ℝ),
    (∑ i, x i ^ 2) = 1 → 0 < r →
    (∃ z : Fin n → ℤ, admissible r z) →
    ∃ y : Fin n → ℤ, admissible r y ∧
      (∀ z : Fin n → ℤ, admissible r z → score x z ≤ score x y) ∧
      ∃ t : ℝ, 0 ≤ t ∧ ∀ i, |t * x i - (y i : ℝ)| ≤ 1 / 2) := by
  intro h
  let x : Fin 3 → ℝ := ![12/73, 12/73, 71/73]
  let z0 : Fin 3 → ℤ := ![0, 1, 4]
  have h17 : (Real.sqrt 17)^2 = 17 := Real.sq_sqrt (by norm_num)
  have hz0 : admissible (Real.sqrt 17) z0 := by
    constructor
    · decide
    · have e : normSq z0 = 17 := by decide
      rw [e, h17]
      norm_num
  obtain ⟨y, hy, hmax, t, _, ht⟩ := h 3 x (Real.sqrt 17)
    (by simp [x, Fin.sum_univ_three]; norm_num) (Real.sqrt_pos.mpr (by norm_num)) ⟨z0, hz0⟩
  have hN : normSq y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    simp [normSq, Fin.sum_univ_three]
  have hN0 : 0 < normSq y := hy.1
  have hN17 : normSq y ≤ 17 := by
    have := hy.2
    rw [h17] at this
    exact_mod_cast this
  have hs := hmax z0 hz0
  have e0 : score x z0 = (296/73) / Real.sqrt 17 := by
    have e : normSq z0 = 17 := by decide
    unfold score
    rw [e]
    simp [x, z0, Fin.sum_univ_three]
    norm_num
  have e1 : score x y = ((12 * y 0 + 12 * y 1 + 71 * y 2 : ℤ) / 73 : ℝ) / Real.sqrt (normSq y : ℝ) := by
    unfold score
    congr 1
    simp [x, Fin.sum_univ_three]
    ring
  rw [e0, e1] at hs
  have hNr : (0:ℝ) < (normSq y : ℝ) := by exact_mod_cast hN0
  have hsq : 0 < Real.sqrt (normSq y : ℝ) := Real.sqrt_pos.mpr hNr
  have hs17 : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_div_iff₀ hs17 hsq] at hs
  set S : ℤ := 12 * y 0 + 12 * y 1 + 71 * y 2 with hS
  have hSpos : (0:ℝ) < (S:ℝ) := by
    have h1 : 0 < (296/73 : ℝ) * Real.sqrt (normSq y : ℝ) := mul_pos (by norm_num) hsq
    have h2 : 0 < (S:ℝ)/73 * Real.sqrt 17 := lt_of_lt_of_le h1 hs
    have h3 := (pos_iff_pos_of_mul_pos h2).mpr hs17
    linarith
  have hS0 : 0 ≤ S := by exact_mod_cast hSpos.le
  have hSsq : 296^2 * normSq y ≤ 17 * S^2 := by
    have h1 := mul_self_le_mul_self (mul_nonneg (by norm_num) hsq.le) hs
    have h2 : Real.sqrt (normSq y : ℝ) * Real.sqrt (normSq y : ℝ) = (normSq y : ℝ) :=
      Real.mul_self_sqrt hNr.le
    have h3 : Real.sqrt 17 * Real.sqrt 17 = 17 := Real.mul_self_sqrt (by norm_num)
    have h4 : (296:ℝ)^2 * (normSq y : ℝ) ≤ 17 * (S:ℝ)^2 := by
      have a : (296/73 : ℝ) * Real.sqrt (normSq y : ℝ) * ((296/73) * Real.sqrt (normSq y : ℝ))
          = (296/73)^2 * (normSq y : ℝ) := by
        linear_combination (296/73 : ℝ)^2 * h2
      have b : (S:ℝ)/73 * Real.sqrt 17 * ((S:ℝ)/73 * Real.sqrt 17) = ((S:ℝ)/73)^2 * 17 := by
        linear_combination ((S:ℝ)/73)^2 * h3
      rw [a, b] at h1
      nlinarith [h1]
    exact_mod_cast h4
  have key : ∀ a ∈ Finset.Icc (-4:ℤ) 4, ∀ b ∈ Finset.Icc (-4:ℤ) 4, ∀ c ∈ Finset.Icc (-4:ℤ) 4,
      0 < a^2+b^2+c^2 → a^2+b^2+c^2 ≤ 17 → 0 ≤ 12*a+12*b+71*c →
      296^2 * (a^2+b^2+c^2) ≤ 17 * (12*a+12*b+71*c)^2 →
      (a = 0 ∧ b = 1 ∧ c = 4) ∨ (a = 1 ∧ b = 0 ∧ c = 4) := by decide
  have hb : ∀ i : Fin 3, y i ∈ Finset.Icc (-4:ℤ) 4 := by
    intro i
    have h1 : y i ^ 2 ≤ normSq y :=
      Finset.single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Finset.mem_Icc]
    constructor <;> nlinarith
  rw [hN] at hN0 hN17 hSsq
  have hk := key _ (hb 0) _ (hb 1) _ (hb 2) hN0 hN17 hS0 hSsq
  have t0 := abs_le.mp (ht 0)
  have t1 := abs_le.mp (ht 1)
  have t2 := abs_le.mp (ht 2)
  simp [x] at t0 t1 t2
  rcases hk with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · rw [a] at t0
    rw [c] at t2
    push_cast at t0 t2
    linarith [t0.2, t2.1]
  · rw [b] at t1
    rw [c] at t2
    push_cast at t1 t2
    linarith [t1.2, t2.1]
end OMAAux_S_mo_304817

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304817.main) := by exact @OMAAux_S_mo_304817.main_aux
