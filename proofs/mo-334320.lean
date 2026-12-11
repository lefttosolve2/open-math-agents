import OMAStatements.S_mo_334320
import Mathlib

open OMA.S_mo_334320 Filter in
/-- Direct differentiation: y' is locally E4'/(4y^3), so y1 is differentiable and the
hypergeometric ODEs reduce to rational identities (E2 cancels); Pfaff via the factor
E/(z-1); the coefficient recurrence by induction. -/
theorem OMA.solution : type_of% @OMA.S_mo_334320.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E2 E4 E6 y y' t hE2 hE4 hE6 hy hy4 h4 h6 hd
    dsimp only
    have hyt : y t ≠ 0 := by
      intro h; apply h4; rw [← hy4 t, h]; ring
    have hrel : ∀ τ, 4 * y τ ^ 3 * y' τ = (E2 τ * E4 τ - E6 τ) / 3 := by
      intro τ
      have h1 : HasDerivAt (fun s => y s ^ 4) ((4 : ℕ) * y τ ^ (4 - 1) * y' τ) τ := (hy τ).pow 4
      have h2 : (fun s => y s ^ 4) = E4 := funext hy4
      rw [h2] at h1
      have := h1.unique (hE4 τ)
      simpa using this
    have hev : ∀ᶠ τ in nhds t, y τ ≠ 0 := (hy t).continuousAt.eventually_ne hyt
    have hyg : y' =ᶠ[nhds t] (fun τ => (E2 τ * E4 τ - E6 τ) / 3 / (4 * y τ ^ 3)) :=
      hev.mono (fun τ hτ => by
        rw [eq_div_iff (mul_ne_zero four_ne_zero (pow_ne_zero 3 hτ))]
        linear_combination hrel τ)
    have hyt' : y' t = (E2 t * E4 t - E6 t) / 3 / (4 * y t ^ 3) := hyg.eq_of_nhds
    have hgd := ((((hE2 t).mul (hE4 t)).sub (hE6 t)).div_const 3).div (((hy t).pow 3).const_mul 4)
      (mul_ne_zero four_ne_zero (pow_ne_zero 3 hyt))
    have hy'd := hgd.congr_of_eventuallyEq hyg
    have hxt : (1 - E6 t ^ 2 / E4 t ^ 3) ≠ 0 := by
      intro h; apply hd
      have e : E4 t ^ 3 - E6 t ^ 2 = (1 - E6 t ^ 2 / E4 t ^ 3) * E4 t ^ 3 := by
        rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero 3 h4), one_mul]
      rw [e, h, zero_mul]
    have hx := (((hE6 t).pow 2).div ((hE4 t).pow 3) (pow_ne_zero 3 h4)).const_sub 1
    have hden := ((hE6 t).div (hE4 t) h4).mul hx
    have hdenne : E6 t / E4 t * (1 - E6 t ^ 2 / E4 t ^ 3) ≠ 0 :=
      mul_ne_zero (div_ne_zero h6 h4) hxt
    have hy1 := hy'd.div hden hdenne
    refine ⟨hx.congr_deriv ?_, _, hy1, ?_⟩
    · simp only [Pi.pow_apply,
        Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp
      ring
    · simp only [hypODE, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply,
        Nat.cast_ofNat, Nat.reduceSub, pow_one]
      rw [hyt']
      rw [← hy4 t] at hxt ⊢
      have h12 : (y t ^ 4) ^ 3 - E6 t ^ 2 ≠ 0 := by rw [hy4]; exact hd
      clear hgd hy'd hx hden hy1 hev hyg hrel hE2 hE4 hE6 hy hdenne hyt' h4 hd
      have h13 : y t ^ 12 - E6 t ^ 2 ≠ 0 := by
        rw [show y t ^ 12 = (y t ^ 4) ^ 3 by ring]; exact h12
      field_simp
      ring
  · intro E2 E4 E6 w w' t hE2 hE4 hE6 hw hw6 h4 h6 hd
    dsimp only
    have hwt : w t ≠ 0 := by
      intro h; apply h6; rw [← hw6 t, h]; ring
    have hrel : ∀ τ, 6 * w τ ^ 5 * w' τ = (E2 τ * E6 τ - E4 τ ^ 2) / 2 := by
      intro τ
      have h1 : HasDerivAt (fun s => w s ^ 6) ((6 : ℕ) * w τ ^ (6 - 1) * w' τ) τ := (hw τ).pow 6
      have h2 : (fun s => w s ^ 6) = E6 := funext hw6
      rw [h2] at h1
      have := h1.unique (hE6 τ)
      simpa using this
    have hev : ∀ᶠ τ in nhds t, w τ ≠ 0 := (hw t).continuousAt.eventually_ne hwt
    have hyg : w' =ᶠ[nhds t] (fun τ => (E2 τ * E6 τ - E4 τ ^ 2) / 2 / (6 * w τ ^ 5)) :=
      hev.mono (fun τ hτ => by
        rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 5 hτ))]
        linear_combination hrel τ)
    have hwt' : w' t = (E2 t * E6 t - E4 t ^ 2) / 2 / (6 * w t ^ 5) := hyg.eq_of_nhds
    have hgd := ((((hE2 t).mul (hE6 t)).sub ((hE4 t).pow 2)).div_const 2).div
      (((hw t).pow 5).const_mul 6) (mul_ne_zero (by norm_num) (pow_ne_zero 5 hwt))
    have hw'd := hgd.congr_of_eventuallyEq hyg
    have hzt : (1 - E4 t ^ 3 / E6 t ^ 2) ≠ 0 := by
      intro h; apply hd
      have e : E4 t ^ 3 - E6 t ^ 2 = -((1 - E4 t ^ 3 / E6 t ^ 2) * E6 t ^ 2) := by
        rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h6), one_mul]; ring
      rw [e, h, zero_mul, neg_zero]
    have hxt : (1 - E6 t ^ 2 / E4 t ^ 3) ≠ 0 := by
      intro h; apply hd
      have e : E4 t ^ 3 - E6 t ^ 2 = (1 - E6 t ^ 2 / E4 t ^ 3) * E4 t ^ 3 := by
        rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero 3 h4), one_mul]
      rw [e, h, zero_mul]
    have hz := (((hE4 t).pow 3).div ((hE6 t).pow 2) (pow_ne_zero 2 h6)).const_sub 1
    have hden := (((hE4 t).pow 2).div (hE6 t) h6).mul hz
    have hdenne : E4 t ^ 2 / E6 t * (1 - E4 t ^ 3 / E6 t ^ 2) ≠ 0 :=
      mul_ne_zero (div_ne_zero (pow_ne_zero 2 h4) h6) hzt
    have hw1 := hw'd.div hden hdenne
    refine ⟨?_, hz.congr_deriv ?_, _, hw1, ?_⟩
    · have hx1 : (1 - E6 t ^ 2 / E4 t ^ 3) - 1 ≠ 0 := by
        rw [sub_sub_cancel_left, neg_ne_zero]; exact div_ne_zero (pow_ne_zero 2 h6) (pow_ne_zero 3 h4)
      rw [eq_div_iff hx1]
      field_simp
      ring
    · simp only [Pi.pow_apply,
        Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp
      ring
    · simp only [hypODE, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply,
        Nat.cast_ofNat, Nat.reduceSub, pow_one]
      rw [hwt']
      rw [← hw6 t] at hzt ⊢
      have h12 : E4 t ^ 3 - (w t ^ 6) ^ 2 ≠ 0 := by rw [hw6]; exact hd
      clear hgd hw'd hz hden hw1 hev hyg hrel hE2 hE4 hE6 hw hdenne hwt' h6 hd hxt
      have h13 : E4 t ^ 3 - w t ^ 12 ≠ 0 := by
        rw [show w t ^ 12 = (w t ^ 6) ^ 2 by ring]; exact h12
      field_simp
      ring_nf
      rw [show (-(w t ^ 12 * E4 t ^ 3 * 2) + w t ^ 24 + E4 t ^ 6) = (E4 t ^ 3 - w t ^ 12) ^ 2 by ring]
      field_simp
      ring
  · intro a b c F F' F'' z hF hF' hz hode
    have hz1 : z - 1 ≠ 0 := (sub_neg.mpr hz).ne
    have hz2 : 1 - z ≠ 0 := (sub_pos.mpr hz).ne'
    have hE : ∀ u : ℝ, u < 1 → HasDerivAt (fun u => Real.exp (-a * Real.log (1 - u)))
        (Real.exp (-a * Real.log (1 - u)) * (a / (1 - u))) u := by
      intro u hu
      have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by
        simpa using (hasDerivAt_id' u).const_sub 1
      have h2 := ((h1.log (sub_pos.mpr hu).ne').const_mul (-a)).exp
      refine h2.congr_deriv ?_
      ring
    have hw : ∀ u : ℝ, u < 1 → HasDerivAt (fun u : ℝ => u / (u - 1)) (-1 / (u - 1) ^ 2) u := by
      intro u hu
      have := (hasDerivAt_id' u).div ((hasDerivAt_id' u).sub_const 1) (sub_neg.mpr hu).ne
      refine this.congr_deriv ?_
      ring
    have hG1 : ∀ u : ℝ, u < 1 → HasDerivAt (pfaffTransform a F)
        (Real.exp (-a * Real.log (1 - u)) * (a / (1 - u)) * F (u / (u - 1)) +
          Real.exp (-a * Real.log (1 - u)) * (F' (u / (u - 1)) * (-1 / (u - 1) ^ 2))) u := by
      intro u hu
      exact (hE u hu).mul ((hF (u / (u - 1))).comp u (hw u hu))
    have hev : deriv (pfaffTransform a F) =ᶠ[nhds z] (fun u =>
        Real.exp (-a * Real.log (1 - u)) * (a / (1 - u)) * F (u / (u - 1)) +
          Real.exp (-a * Real.log (1 - u)) * (F' (u / (u - 1)) * (-1 / (u - 1) ^ 2))) := by
      filter_upwards [Iio_mem_nhds hz] with u hu
      exact (hG1 u hu).deriv
    have h1z : HasDerivAt (fun u : ℝ => 1 - u) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub 1
    have ha := (hasDerivAt_const z a).div h1z hz2
    have hFW := (hF (z / (z - 1))).comp z (hw z hz)
    have hF'W := (hF' (z / (z - 1))).comp z (hw z hz)
    have hq := (hasDerivAt_const z (-1 : ℝ)).div (((hasDerivAt_id' z).sub_const 1).pow 2)
      (pow_ne_zero 2 hz1)
    have hG1d := (((hE z hz).mul ha).mul hFW).add ((hE z hz).mul (hF'W.mul hq))
    have hd2 := (hG1d.congr_of_eventuallyEq hev).deriv
    rw [(hG1 z hz).deriv, hd2]
    refine Eq.trans ?_ (show Real.exp (-a * Real.log (1 - z)) / (z - 1) * hypODE a b c (z / (z - 1))
      (F (z / (z - 1))) (F' (z / (z - 1))) (F'' (z / (z - 1))) = 0 by rw [hode, mul_zero])
    clear hd2 hG1d hev hG1 hode
    simp only [hypODE, pfaffTransform, Function.comp, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply,
      Pi.div_apply, Pi.add_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b c u hc
      have hpc : ∀ n, ∏ k ∈ Finset.range n, (c + (k : ℝ)) ≠ 0 := by
        intro n; rw [Finset.prod_ne_zero_iff]; intro k _; exact hc k
      have h0 : hypCoeff a b c 0 = 1 := by simp [hypCoeff, poch]
      have hrec : ∀ n : ℕ, ((n : ℝ) + 1) * (c + n) * hypCoeff a b c (n + 1) =
          (a + n) * (b + n) * hypCoeff a b c n := by
        intro n
        have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        have h1 := hpc n
        have hcn := hc n
        simp only [hypCoeff, poch, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul,
          Nat.cast_succ]
        field_simp
      constructor
      · rintro ⟨hu0, hu⟩ n
        induction n with
        | zero => rw [hu0, h0]
        | succ n ih =>
          have h1 := hu n
          rw [ih] at h1
          have hne : ((n : ℝ) + 1) * (c + n) ≠ 0 := mul_ne_zero (by positivity) (hc n)
          apply mul_left_cancel₀ hne
          rw [h1, hrec n]
      · intro h
        exact ⟨by rw [h, h0], fun n => by rw [h, h]; exact hrec n⟩
    · norm_num [hypCoeff, poch]
    · norm_num [hypCoeff, poch]
    · norm_num [hypCoeff, poch]
    · norm_num [hypCoeff, poch]
