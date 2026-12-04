import OMAStatements.S_mo_448003
import Mathlib

namespace OMA.MO448003

open OMA.S_mo_448003 Matrix

/-- The three off-diagonal symmetric matrix units. -/
def A : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![0, 0, 0; 0, 0, 1; 0, 1, 0], !![0, 0, 1; 0, 0, 0; 1, 0, 0], !![0, 1, 0; 1, 0, 0; 0, 0, 0]]

lemma A_herm : ∀ i, (A i).IsHermitian := by
  intro i
  fin_cases i <;> (ext a b; fin_cases a <;> fin_cases b <;> simp [A, Matrix.conjTranspose])

lemma sumA (x : EuclideanSpace ℝ (Fin 3)) :
    (∑ i, ((x i : ℝ) : ℝ) • A i) = !![0, x 2, x 1; x 2, 0, x 0; x 1, x 0, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [A, Fin.sum_univ_three, Matrix.sum_apply]

/-- The key spectral bound `‖X(x) v‖² ≤ (4/3) ‖x‖² ‖v‖²`. -/
lemma key (x v : EuclideanSpace ℝ (Fin 3)) :
    ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (∑ i, ((x i : ℝ) : ℝ) • A i) v‖ ^ 2
      ≤ 4 / 3 * ‖x‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [sumA, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have h0 : (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) !![0, x 2, x 1; x 2, 0, x 0; x 1, x 0, 0] v) 0
      = x 2 * v 1 + x 1 * v 2 := by
    change (!![0, x 2, x 1; x 2, 0, x 0; x 1, x 0, 0] *ᵥ (WithLp.ofLp v)) 0 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h1 : (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) !![0, x 2, x 1; x 2, 0, x 0; x 1, x 0, 0] v) 1
      = x 2 * v 0 + x 0 * v 2 := by
    change (!![0, x 2, x 1; x 2, 0, x 0; x 1, x 0, 0] *ᵥ (WithLp.ofLp v)) 1 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h2 : (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) !![0, x 2, x 1; x 2, 0, x 0; x 1, x 0, 0] v) 2
      = x 1 * v 0 + x 0 * v 1 := by
    change (!![0, x 2, x 1; x 2, 0, x 0; x 1, x 0, 0] *ᵥ (WithLp.ofLp v)) 2 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [h0, h1, h2]
  nlinarith [sq_nonneg (x 0 * v 1 - x 1 * v 0), sq_nonneg (x 0 * v 2 - x 2 * v 0),
    sq_nonneg (x 1 * v 2 - x 2 * v 1), sq_nonneg (x 0 * v 0 - x 1 * v 1),
    sq_nonneg (x 0 * v 0 - x 2 * v 2), sq_nonneg (x 1 * v 1 - x 2 * v 2)]

/-- Global bound: `f ≤ sqrt (4/3)` everywhere. -/
lemma ratio_eq (x : EuclideanSpace ℝ (Fin 3)) : ratio A x =
    ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (∑ i, ((x i : ℝ) : ℝ) • A i)‖ / ‖x‖ := rfl

lemma ratio_le (x : EuclideanSpace ℝ (Fin 3)) : ratio A x ≤ Real.sqrt (4 / 3) := by
  rw [ratio_eq]
  by_cases hx : x = 0
  · subst hx
    rw [norm_zero, div_zero]
    positivity
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [div_le_iff₀ hxpos]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  have hk := key x v
  have hs : Real.sqrt (4 / 3) ^ 2 = 4 / 3 := Real.sq_sqrt (by norm_num)
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (∑ i, ((x i : ℝ) : ℝ) • A i) v‖ ^ 2
      ≤ 4 / 3 * ‖x‖ ^ 2 * ‖v‖ ^ 2 := hk
    _ = (Real.sqrt (4 / 3) * ‖x‖ * ‖v‖) ^ 2 := by rw [mul_pow, mul_pow, hs]

/-- The candidate maximisers: sign vectors with product `1`. -/
noncomputable def pt (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[a, b, c]

@[simp] lemma pt0 (a b c : ℝ) : pt a b c 0 = a := by simp [pt]
@[simp] lemma pt1 (a b c : ℝ) : pt a b c 1 = b := by simp [pt]
@[simp] lemma pt2 (a b c : ℝ) : pt a b c 2 = c := by simp [pt]

lemma norm_pt_sq (a b c : ℝ) : ‖pt a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

lemma ratio_ge (a b c : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
    (habc : a * b * c = 1) : Real.sqrt (4 / 3) ≤ ratio A (pt a b c) := by
  have hn : ‖pt a b c‖ ^ 2 = 3 := by rw [norm_pt_sq]; linarith
  have hpos : 0 < ‖pt a b c‖ := by
    rcases (norm_nonneg (pt a b c)).eq_or_lt with h | h
    · rw [← h] at hn; norm_num at hn
    · exact h
  rw [ratio_eq, le_div_iff₀ hpos]
  set T := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (∑ i, ((pt a b c i : ℝ) : ℝ) • A i) with hT
  have hTv : ‖T (pt a b c)‖ ^ 2 = 4 * ‖pt a b c‖ ^ 2 := by
    rw [hT, sumA, EuclideanSpace.norm_sq_eq, norm_pt_sq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, pt0, pt1, pt2]
    have h0 : (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) !![0, c, b; c, 0, a; b, a, 0] (pt a b c)) 0
        = c * b + b * c := by
      change (!![0, c, b; c, 0, a; b, a, 0] *ᵥ (WithLp.ofLp (pt a b c))) 0 = _
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, pt]
    have h1 : (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) !![0, c, b; c, 0, a; b, a, 0] (pt a b c)) 1
        = c * a + a * c := by
      change (!![0, c, b; c, 0, a; b, a, 0] *ᵥ (WithLp.ofLp (pt a b c))) 1 = _
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, pt]
    have h2 : (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) !![0, c, b; c, 0, a; b, a, 0] (pt a b c)) 2
        = b * a + a * b := by
      change (!![0, c, b; c, 0, a; b, a, 0] *ᵥ (WithLp.ofLp (pt a b c))) 2 = _
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, pt]
    rw [h0, h1, h2]
    nlinarith [ha, hb, hc]
  have hle : ‖T (pt a b c)‖ ≤ ‖T‖ * ‖pt a b c‖ := T.le_opNorm _
  have h2 : ‖T (pt a b c)‖ = 2 * ‖pt a b c‖ := by
    have : ‖T (pt a b c)‖ ^ 2 = (2 * ‖pt a b c‖) ^ 2 := by rw [hTv]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (by norm_num)).mp this
  have hT2 : 2 ≤ ‖T‖ := by
    rw [h2] at hle
    exact le_of_mul_le_mul_right hle hpos
  have hs : Real.sqrt (4 / 3) ^ 2 = 4 / 3 := Real.sq_sqrt (by norm_num)
  have : Real.sqrt (4 / 3) * ‖pt a b c‖ ≤ 2 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, hs, hn]; norm_num
  linarith

lemma locmax (a b c : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
    (habc : a * b * c = 1) : pt a b c ≠ 0 ∧ IsLocalMax (ratio A) (pt a b c) := by
  constructor
  · intro h
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h
    simp at this
    rw [this] at ha; norm_num at ha
  · exact Filter.Eventually.of_forall fun y => (ratio_le y).trans (ratio_ge a b c ha hb hc habc)

end OMA.MO448003

open OMA.MO448003 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448003.main) := by
  intro h
  have key := h ℝ 3 3 A A_herm
    {pt 1 1 1, pt 1 (-1) (-1), pt (-1) 1 (-1), pt (-1) (-1) 1}
    (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact locmax _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by
      intro x hx y hy hc
      obtain ⟨c, hc⟩ := hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hc
      have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) hc
      have e2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hc
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        first
          | rfl
          | (exfalso; simp at e0 e1 e2; linarith))
  have hcard : ({pt 1 1 1, pt 1 (-1) (-1), pt (-1) 1 (-1), pt (-1) (-1) 1} :
      Set (EuclideanSpace ℝ (Fin 3))).encard = 4 := by
    have d : ∀ a b c a' b' c' : ℝ, (a ≠ a' ∨ b ≠ b' ∨ c ≠ c') → pt a b c ≠ pt a' b' c' := by
      intro a b c a' b' c' hne heq
      have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) heq
      have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) heq
      have e2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) heq
      simp at e0 e1 e2
      rcases hne with h | h | h
      · exact h e0
      · exact h e1
      · exact h e2
    rw [Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_insert_of_notMem,
      Set.encard_singleton]
    · norm_num
    · simp only [Set.mem_singleton_iff]
      exact d _ _ _ _ _ _ (by norm_num)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨d _ _ _ _ _ _ (by norm_num), d _ _ _ _ _ _ (by norm_num)⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨d _ _ _ _ _ _ (by norm_num), d _ _ _ _ _ _ (by norm_num), d _ _ _ _ _ _ (by norm_num)⟩
  rw [hcard] at key
  norm_num at key
