import OMAStatements.S_mo_436138
import Mathlib

open OMA.S_mo_436138

theorem OMA.solution : type_of% @OMA.S_mo_436138.main := by
  rintro ⟨a, b⟩ hz w
  -- one-variable restrictions
  have hx : IsLocalMin (fun t : ℝ => p t b) a :=
    IsLocalMin.comp_continuous (g := fun t : ℝ => ((t, b) : ℝ × ℝ)) hz
      (Continuous.continuousAt (by fun_prop))
  have hy : IsLocalMin (fun t : ℝ => p a t) b :=
    IsLocalMin.comp_continuous (g := fun t : ℝ => ((a, t) : ℝ × ℝ)) hz
      (Continuous.continuousAt (by fun_prop))
  have dx : HasDerivAt (fun t : ℝ => p t b) (4 * a * (a ^ 2 - 1) + 8 * a * b ^ 2) a := by
    have h := ((((hasDerivAt_pow 2 a).sub_const 1).pow 2).add
      (((hasDerivAt_pow 2 a).const_mul 4).mul_const (b ^ 2))).add (hasDerivAt_const a (b ^ 4))
    exact h.congr_deriv (by push_cast; ring)
  have dy : HasDerivAt (fun t : ℝ => p a t) (8 * a ^ 2 * b + 4 * b ^ 3) b := by
    have h := ((hasDerivAt_const b ((a ^ 2 - 1) ^ 2)).add
      ((hasDerivAt_pow 2 b).const_mul (4 * a ^ 2))).add (hasDerivAt_pow 4 b)
    exact h.congr_deriv (by push_cast; ring)
  have ex := hx.hasDerivAt_eq_zero dx
  have ey := hy.hasDerivAt_eq_zero dy
  have hb : b = 0 := by
    have : b * (2 * a ^ 2 + b ^ 2) = 0 := by linear_combination ey / 4
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · nlinarith [sq_nonneg a, sq_nonneg b]
  subst hb
  have ha : a * (a ^ 2 - 1) = 0 := by linear_combination ex / 4
  rcases mul_eq_zero.1 ha with h | h
  · -- a = 0 is not a local minimum
    exfalso
    subst h
    have hf : IsLocalMin (fun t : ℝ => p t 0) 0 := hx
    have hev := (hf.filter_mono nhdsWithin_le_nhds : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioo 0 1),
      p 0 0 ≤ p t 0)
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioo 0 1) := self_mem_nhdsWithin
    haveI : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]; simp
    obtain ⟨t, ht, ht'⟩ := (hev.and (Filter.eventually_mem_set.2 hmem)).exists
    simp only [p] at ht
    have h1 : 0 < t ^ 2 := by have := ht'.1; positivity
    have h2 : t ^ 2 < 1 := by nlinarith [ht'.1, ht'.2]
    nlinarith [mul_pos h1 (by linarith : (0:ℝ) < 1 - t ^ 2)]
  · have : p a 0 = 0 := by unfold p; rw [show a ^ 2 - 1 = 0 by linear_combination h - (0:ℝ)]; ring
    simp only at this ⊢
    rw [this]
    unfold p; positivity
