import OMAStatements.S_mo_154976

open OMA.S_mo_154976

namespace OMA.P_mo_154976

lemma summ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X) (hT : Summable (fun k : ℕ ↦ ‖T ^ k‖)) (x : X) :
    Summable (fun k : ℕ ↦ ‖(T ^ k) x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => (T ^ k).le_opNorm x)
    (hT.mul_right ‖x‖)

end OMA.P_mo_154976

open OMA.P_mo_154976 in
theorem OMA.solution : type_of% @OMA.S_mo_154976.main := by
  intro X _ _ _ _ T hT
  set N : X → ℝ := fun x => ∑' k : ℕ, ‖(T ^ k) x‖ with hN
  have hS := summ T hT
  have hge : ∀ x, ‖x‖ ≤ N x := by
    intro x
    have := (hS x).le_tsum 0 (fun _ _ => norm_nonneg _)
    rw [show (T ^ 0) x = x from rfl] at this
    exact this
  have hsmul : ∀ (r : ℝ) x, N (r • x) = |r| * N x := by
    intro r x
    simp only [hN, map_smul, norm_smul, Real.norm_eq_abs]
    exact tsum_mul_left
  have hadd : ∀ x y, N (x + y) ≤ N x + N y := by
    intro x y
    simp only [hN]
    rw [← (hS x).tsum_add (hS y)]
    exact (hS (x + y)).tsum_le_tsum (fun k => by rw [map_add]; exact norm_add_le _ _)
      ((hS x).add (hS y))
  refine ⟨N, ∑' k : ℕ, ‖T ^ k‖, ?_, hsmul, hadd, ?_, ?_⟩
  · intro x
    refine ⟨hge x, ?_⟩
    simp only [hN]
    rw [← tsum_mul_right]
    exact (hS x).tsum_le_tsum (fun k => (T ^ k).le_opNorm x) (hT.mul_right ‖x‖)
  · intro x y hx hy hxy
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp [hN] at hx
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp [hN] at hy
    have hnr : ¬ SameRay ℝ x y := by
      intro hr
      obtain ⟨r1, r2, h1, h2, he⟩ := hr.exists_pos hx0 hy0
      have e1 := hsmul r1 x
      have e2 := hsmul r2 y
      rw [he, e2, hx, hy, abs_of_pos h1, abs_of_pos h2] at e1
      simp only [mul_one] at e1
      subst e1
      exact hxy (smul_right_injective X h1.ne' he)
    have key : ∀ k : ℕ, ‖(T ^ k) ((1 / 2 : ℝ) • (x + y))‖ ≤
        (1 / 2 : ℝ) * (‖(T ^ k) x‖ + ‖(T ^ k) y‖) := by
      intro k
      rw [map_smul, map_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    have key0 : ‖(T ^ 0) ((1 / 2 : ℝ) • (x + y))‖ <
        (1 / 2 : ℝ) * (‖(T ^ 0) x‖ + ‖(T ^ 0) y‖) := by
      rw [show (T ^ 0) ((1 / 2 : ℝ) • (x + y)) = (1 / 2 : ℝ) • (x + y) from rfl,
        show (T ^ 0) x = x from rfl, show (T ^ 0) y = y from rfl]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      exact mul_lt_mul_of_pos_left (norm_add_lt_of_not_sameRay hnr) (by norm_num)
    have hsum : Summable (fun k : ℕ => (1 / 2 : ℝ) * (‖(T ^ k) x‖ + ‖(T ^ k) y‖)) :=
      ((hS x).add (hS y)).mul_left _
    calc N ((1 / 2 : ℝ) • (x + y))
        < ∑' k : ℕ, (1 / 2 : ℝ) * (‖(T ^ k) x‖ + ‖(T ^ k) y‖) :=
          (hS _).tsum_lt_tsum key key0 hsum
      _ = (1 / 2 : ℝ) * (N x + N y) := by
          rw [tsum_mul_left, (hS x).tsum_add (hS y)]
      _ = 1 := by rw [hx, hy]; norm_num
  · intro x
    have h1 : N x = ‖x‖ + ∑' k : ℕ, ‖(T ^ (k + 1)) x‖ := by
      simp only [hN]
      rw [(hS x).tsum_eq_zero_add]
      simp
    have h2 : N (T x) = ∑' k : ℕ, ‖(T ^ (k + 1)) x‖ := by
      exact tsum_congr (fun k => by rw [pow_succ]; rfl)
    rw [h1, h2]
    linarith [norm_nonneg x]
