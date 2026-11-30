import OMAStatements.S_mo_144994

open OMA.S_mo_144994

namespace OMA.Mo144994

lemma norm_add_le_twice {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x y : X) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    ‖x + y‖ ≤ 2 * ‖x + t • y‖ := by
  have hdiff : |1 - t| ≤ ‖x + t • y‖ := by
    calc
      |1 - t| = |‖-x‖ - ‖t • y‖| := by
        rw [norm_neg, hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hy, mul_one]
      _ ≤ ‖-x - t • y‖ := abs_norm_sub_norm_le _ _
      _ = ‖x + t • y‖ := by rw [sub_eq_add_neg, ← neg_add, norm_neg]
  have hdecomp : x + y = (x + t • y) + (1 - t) • y := by
    module
  calc
    ‖x + y‖ = ‖(x + t • y) + (1 - t) • y‖ := congrArg norm hdecomp
    _ ≤ ‖x + t • y‖ + ‖(1 - t) • y‖ := norm_add_le _ _
    _ = ‖x + t • y‖ + |1 - t| := by rw [norm_smul, Real.norm_eq_abs, hy, mul_one]
    _ ≤ 2 * ‖x + t • y‖ := by linarith

lemma lowerBound_properties {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x y : X) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    0 ≤ lowerBound x y ∧
      lowerBound x y ≤ ⨅ t : ℝ, ‖x + t • y‖ ∧
      (lowerBound x y = 0 ↔ x = y ∨ x = -y) ∧
      (lowerBound x y = 0 ↔ ∃ c : ℝ, x = c • y) := by
  have hzero : lowerBound x y = 0 ↔ x = y ∨ x = -y := by
    unfold lowerBound
    rw [mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    constructor
    · intro h
      rcases min_choice ‖x - y‖ ‖x + y‖ with hmin | hmin
      · exact Or.inl (sub_eq_zero.mp (norm_eq_zero.mp (hmin ▸ h)))
      · exact Or.inr (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (hmin ▸ h)))
    · rintro (rfl | rfl) <;> simp
  refine ⟨mul_nonneg (by norm_num) (le_min (norm_nonneg _) (norm_nonneg _)),
    le_ciInf ?_, hzero, hzero.trans ?_⟩
  · intro t
    unfold lowerBound
    rcases le_or_gt 0 t with ht | ht
    · have h := norm_add_le_twice x y hx hy t ht
      linarith [min_le_right ‖x - y‖ ‖x + y‖]
    · have h : ‖x - y‖ ≤ 2 * ‖x + t • y‖ := by
        simpa [sub_eq_add_neg] using
          norm_add_le_twice x (-y) hx (by simpa using hy) (-t) (by linarith)
      linarith [min_le_left ‖x - y‖ ‖x + y‖]
  · constructor
    · rintro (rfl | rfl)
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by simp⟩
    · rintro ⟨c, rfl⟩
      have hc : |c| = 1 := by simpa [norm_smul, Real.norm_eq_abs, hy] using hx
      rcases le_or_gt 0 c with h | h
      · rw [abs_of_nonneg h] at hc
        exact Or.inl (by simp [hc])
      · rw [abs_of_neg h] at hc
        have hc' : c = -1 := by linarith
        exact Or.inr (by simp [hc'])

lemma norm_fin_two (x : Fin 2 → ℝ) : ‖x‖ = max |x 0| |x 1| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonempty x).2
    intro i
    fin_cases i
    · exact (Real.norm_eq_abs _).trans_le (le_max_left _ _)
    · exact (Real.norm_eq_abs _).trans_le (le_max_right _ _)
  · apply max_le
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm x (0 : Fin 2)
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm x (1 : Fin 2)

lemma lowerBound_sharp :
    ∃ x y : Fin 2 → ℝ, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      lowerBound x y = 1 ∧ (⨅ t : ℝ, ‖x + t • y‖) = 1 := by
  let x : Fin 2 → ℝ := ![1, 1]
  let y : Fin 2 → ℝ := ![1, -1]
  have hx : ‖x‖ = 1 := by norm_num [norm_fin_two, x]
  have hy : ‖y‖ = 1 := by norm_num [norm_fin_two, y]
  refine ⟨x, y, hx, hy, ?_, ?_⟩
  · norm_num [lowerBound, norm_fin_two, x, y, Pi.add_apply, Pi.sub_apply, min_def, max_def]
  · apply le_antisymm
    · have hb : BddBelow (Set.range fun t : ℝ => ‖x + t • y‖) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨t, rfl⟩
        exact norm_nonneg _
      simpa [hx] using ciInf_le hb (0 : ℝ)
    · apply le_ciInf
      intro t
      have hcoords : ‖x + t • y‖ = max |1 + t| |1 - t| := by
        simp [norm_fin_two, x, y, smul_eq_mul, sub_eq_add_neg]
      rw [hcoords]
      rcases le_or_gt 0 t with ht | ht
      · have h : (1 : ℝ) ≤ 1 + t := by linarith
        exact h.trans ((le_abs_self _).trans (le_max_left _ _))
      · have h : (1 : ℝ) ≤ 1 - t := by linarith
        exact h.trans ((le_abs_self _).trans (le_max_right _ _))

end OMA.Mo144994

theorem OMA.solution : type_of% @OMA.S_mo_144994.main := by
  exact ⟨fun _ _ _ x y hx hy => OMA.Mo144994.lowerBound_properties x y hx hy,
    OMA.Mo144994.lowerBound_sharp⟩
