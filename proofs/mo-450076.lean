import OMAStatements.S_mo_450076
import Mathlib

namespace OMA.P_mo_450076

lemma expOne_add : Complex.exp 1 + 1 ≠ 0 := by
  have he : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  have h := Complex.ofReal_ne_zero.mpr (show Real.exp 1 + 1 ≠ 0 by linarith)
  push_cast at h
  exact h

lemma expOne_sub : Complex.exp 1 - 1 ≠ 0 := by
  have he : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  have h := Complex.ofReal_ne_zero.mpr (show Real.exp 1 - 1 ≠ 0 by linarith)
  push_cast at h
  exact h

lemma boundary (z : ℂ) (k : ℕ) (hR : 3 < Real.pi / 2 + k * (2 * Real.pi))
    (hz : max |z.re| |z.im| = Real.pi / 2 + k * (2 * Real.pi))
    (hpole : Complex.exp z + 1 ≠ 0) :
    1 < ‖z * (Complex.exp z - 1) / (Complex.exp z + 1)‖ := by
  have hnorm : Real.pi / 2 + k * (2 * Real.pi) ≤ ‖z‖ := by
    rw [← hz]
    exact max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
  have hmain : ‖Complex.exp z + 1‖ ≤ 3 * ‖Complex.exp z - 1‖ := by
    by_cases him : |z.im| = Real.pi / 2 + k * (2 * Real.pi)
    · have hcos : Real.cos z.im = 0 := by
        rcases (abs_eq (by linarith)).mp him with h | h
        · rw [h, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
        · rw [h, Real.cos_neg, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
      have hre : (Complex.exp z).re = 0 := by rw [Complex.exp_re, hcos, mul_zero]
      have h2 : ‖Complex.exp z + 1‖ ^ 2 = ‖Complex.exp z - 1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp [hre]
      have heq : ‖Complex.exp z + 1‖ = ‖Complex.exp z - 1‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
      have := norm_nonneg (Complex.exp z - 1)
      linarith
    · have hre : |z.re| = Real.pi / 2 + k * (2 * Real.pi) := by
        rcases max_choice |z.re| |z.im| with h | h
        · rw [h] at hz
          exact hz
        · rw [h] at hz
          exact absurd hz him
      have hexpR : 2 ≤ Real.exp (Real.pi / 2 + k * (2 * Real.pi)) := by
        have := Real.add_one_le_exp (Real.pi / 2 + k * (2 * Real.pi))
        linarith
      have hn : ‖Complex.exp z‖ = Real.exp z.re := Complex.norm_exp z
      rcases (abs_eq (by linarith)).mp hre with h | h
      · have h1 : ‖Complex.exp z + 1‖ ≤ Real.exp (Real.pi / 2 + k * (2 * Real.pi)) + 1 := by
          have := norm_add_le (Complex.exp z) 1
          rw [hn, h, norm_one] at this
          exact this
        have h2 : Real.exp (Real.pi / 2 + k * (2 * Real.pi)) - 1 ≤ ‖Complex.exp z - 1‖ := by
          have := norm_sub_norm_le (Complex.exp z) 1
          rw [hn, h, norm_one] at this
          exact this
        linarith
      · have ha : Real.exp (-(Real.pi / 2 + k * (2 * Real.pi))) ≤ 1 / 2 := by
          rw [Real.exp_neg]
          rw [inv_le_comm₀ (by positivity) (by norm_num)]
          norm_num
          exact hexpR
        have h1 : ‖Complex.exp z + 1‖ ≤ Real.exp (-(Real.pi / 2 + k * (2 * Real.pi))) + 1 := by
          have := norm_add_le (Complex.exp z) 1
          rw [hn, h, norm_one] at this
          exact this
        have h2 : 1 - Real.exp (-(Real.pi / 2 + k * (2 * Real.pi))) ≤ ‖Complex.exp z - 1‖ := by
          have := norm_sub_norm_le (1 : ℂ) (Complex.exp z)
          rw [hn, h, norm_one, norm_sub_rev] at this
          exact this
        linarith
  have hpos : 0 < ‖Complex.exp z + 1‖ := norm_pos_iff.mpr hpole
  have hpos2 : 0 < ‖Complex.exp z - 1‖ := by linarith
  rw [norm_div, norm_mul, lt_div_iff₀ hpos]
  have := mul_pos (show 0 < ‖z‖ - 3 by linarith) hpos2
  nlinarith

end OMA.P_mo_450076

open OMA.P_mo_450076 in
theorem OMA.solution : type_of% @OMA.S_mo_450076.main := by
  refine ⟨fun z => z * (Complex.exp z - 1), fun z => Complex.exp z + 1, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · fun_prop
  · fun_prop
  · rintro z ⟨h1, h2⟩
    have h1' : z * (Complex.exp z - 1) = 0 := h1
    have h2' : Complex.exp z = -1 := by linear_combination h2
    rw [h2'] at h1'
    have hz : z = 0 := by
      have : z * (-2) = 0 := by linear_combination h1'
      simpa using this
    rw [hz, Complex.exp_zero] at h2'
    norm_num at h2'
  · apply Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => (n : ℂ) * (2 * Real.pi * Complex.I))
    · intro a b hab
      have := mul_right_cancel₀ Complex.two_pi_I_ne_zero hab
      exact_mod_cast this
    · intro n
      change (n : ℂ) * (2 * Real.pi * Complex.I)
        * (Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) - 1) = 0
      rw [Complex.exp_nat_mul_two_pi_mul_I]
      ring
  · apply Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => (n : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I)
    · intro a b hab
      have := mul_right_cancel₀ Complex.two_pi_I_ne_zero (add_right_cancel hab)
      exact_mod_cast this
    · intro n
      change Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I) + 1 = 0
      rw [Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
      ring
  · rintro ⟨p, hp⟩
    have hp0 : p = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply Set.infinite_of_injective_forall_mem
        (f := fun n : ℕ => (n : ℂ) * (2 * Real.pi * Complex.I))
      · intro a b hab
        have := mul_right_cancel₀ Complex.two_pi_I_ne_zero hab
        exact_mod_cast this
      · intro n
        change Polynomial.IsRoot p ((n : ℂ) * (2 * Real.pi * Complex.I))
        have h := hp ((n : ℂ) * (2 * Real.pi * Complex.I)) (by
          change Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) + 1 ≠ 0
          rw [Complex.exp_nat_mul_two_pi_mul_I]
          norm_num)
        have h' : (n : ℂ) * (2 * Real.pi * Complex.I)
            * (Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) - 1)
            / (Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) + 1)
            = Polynomial.eval ((n : ℂ) * (2 * Real.pi * Complex.I)) p := h
        rw [Complex.exp_nat_mul_two_pi_mul_I] at h'
        rw [Polynomial.IsRoot, ← h']
        ring
    have h := hp 1 expOne_add
    have h' : 1 * (Complex.exp 1 - 1) / (Complex.exp 1 + 1) = Polynomial.eval 1 p := h
    rw [hp0, Polynomial.eval_zero, one_mul] at h'
    exact (div_ne_zero expOne_sub expOne_add) h'
  · intro c hc
    by_cases h0 : (Complex.exp c + 1 ≠ 0 ∧ c * (Complex.exp c - 1) ≠ 0)
    · refine ⟨0, ?_, ?_, ?_⟩
      · change Complex.exp 0 + 1 ≠ 0
        rw [Complex.exp_zero]
        norm_num
      · change Complex.exp (0 + c) + 1 ≠ 0
        rw [zero_add]
        exact h0.1
      · change (0 + c) * (Complex.exp (0 + c) - 1) / (Complex.exp (0 + c) + 1)
          ≠ 0 * (Complex.exp 0 - 1) / (Complex.exp 0 + 1)
        rw [zero_add, zero_mul, zero_div]
        exact div_ne_zero h0.2 h0.1
    · have hpm : Complex.exp c = 1 ∨ Complex.exp c = -1 := by
        by_contra hcon
        apply h0
        refine ⟨?_, mul_ne_zero hc ?_⟩
        · intro h
          exact hcon (Or.inr (by linear_combination h))
        · intro h
          exact hcon (Or.inl (by linear_combination h))
      have hcc : Complex.exp (1 + c + c) = Complex.exp 1 := by
        rw [Complex.exp_add, Complex.exp_add]
        rcases hpm with h | h <;> rw [h] <;> ring
      have h1c : Complex.exp (1 + c) + 1 ≠ 0 := by
        rw [Complex.exp_add]
        rcases hpm with h | h <;> rw [h]
        · rw [mul_one]
          exact expOne_add
        · intro hh
          exact expOne_sub (by linear_combination -hh)
      by_cases hA : (1 + c) * (Complex.exp (1 + c) - 1) / (Complex.exp (1 + c) + 1)
          = 1 * (Complex.exp 1 - 1) / (Complex.exp 1 + 1)
      · refine ⟨1 + c, h1c, ?_, ?_⟩
        · change Complex.exp (1 + c + c) + 1 ≠ 0
          rw [hcc]
          exact expOne_add
        · change (1 + c + c) * (Complex.exp (1 + c + c) - 1) / (Complex.exp (1 + c + c) + 1)
            ≠ (1 + c) * (Complex.exp (1 + c) - 1) / (Complex.exp (1 + c) + 1)
          rw [hA, hcc]
          intro hh
          have hq : (Complex.exp 1 - 1) / (Complex.exp 1 + 1) ≠ 0 :=
            div_ne_zero expOne_sub expOne_add
          have : (c + c) * ((Complex.exp 1 - 1) / (Complex.exp 1 + 1)) = 0 := by
            linear_combination hh
          rcases mul_eq_zero.mp this with h | h
          · apply hc
            have : (2 : ℂ) * c = 0 := by linear_combination h
            simpa using this
          · exact hq h
      · exact ⟨1, expOne_add, h1c, hA⟩
  · refine ⟨1, one_pos, ?_⟩
    intro y hy
    have hcont : ContinuousOn y (Set.Ici 0) := fun t ht => (hy t ht).2.1.continuousWithinAt
    have hNcont : ContinuousOn (fun t => max |(y t).re| |(y t).im|) (Set.Ici 0) := by
      exact ContinuousOn.sup
        (continuous_abs.comp_continuousOn (Complex.continuous_re.comp_continuousOn hcont))
        (continuous_abs.comp_continuousOn (Complex.continuous_im.comp_continuousOn hcont))
    obtain ⟨k, hk⟩ := exists_nat_gt (max 3 (max |(y 0).re| |(y 0).im|))
    have hpi := Real.pi_gt_three
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkR : (k : ℝ) ≤ Real.pi / 2 + k * (2 * Real.pi) := by nlinarith
    have hR3 : 3 < Real.pi / 2 + k * (2 * Real.pi) := lt_of_lt_of_le
      (lt_of_le_of_lt (le_max_left _ _) hk) hkR
    have hRN : max |(y 0).re| |(y 0).im| < Real.pi / 2 + k * (2 * Real.pi) := lt_of_lt_of_le
      (lt_of_le_of_lt (le_max_right _ _) hk) hkR
    have key : ∀ t : ℝ, 0 ≤ t →
        max |(y t).re| |(y t).im| < Real.pi / 2 + k * (2 * Real.pi) := by
      intro t ht
      by_contra hcon
      have hcon := not_lt.mp hcon
      have hsub := intermediate_value_Icc ht (hNcont.mono Set.Icc_subset_Ici_self)
      obtain ⟨s, hs, hsR⟩ := hsub ⟨hRN.le, hcon⟩
      obtain ⟨hpole, -, hle⟩ := hy s hs.1
      have := boundary (y s) k hR3 hsR hpole
      exact absurd hle (not_le.mpr this)
    refine ⟨2 * (Real.pi / 2 + k * (2 * Real.pi)), fun t ht => ?_⟩
    have h1 := key t ht
    have h2 := Complex.norm_le_abs_re_add_abs_im (y t)
    have h3 := le_max_left |(y t).re| |(y t).im|
    have h4 := le_max_right |(y t).re| |(y t).im|
    linarith
