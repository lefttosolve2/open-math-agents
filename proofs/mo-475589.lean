import OMAStatements.S_mo_475589
import Mathlib

namespace OMA.P475589

/-- The points `e^{2 pi i t}` with `0 ≤ t < 3/4` avoid the open fourth quadrant. -/
lemma not_fourth (θ : ℝ) (t : ℝ) (k : ℤ) (hθ : θ = 2 * Real.pi * t + k * (2 * Real.pi))
    (ht0 : 0 ≤ t) (ht1 : t < 3 / 4) :
    ¬ (0 < Real.cos θ ∧ Real.sin θ < 0) := by
  rintro ⟨hc, hs⟩
  rw [hθ, Real.cos_add_int_mul_two_pi] at hc
  rw [hθ, Real.sin_add_int_mul_two_pi] at hs
  have hpi := Real.pi_pos
  by_cases h : t ≤ 1 / 2
  · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * t) (by positivity) (by nlinarith)
    linarith
  · push_neg at h
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := 2 * Real.pi * t) (by nlinarith) (by nlinarith)
    linarith

lemma sqrt2_bounds : (1.41 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.42 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Of two consecutive integers, at least one has `fract(n √2) < 3/4`. -/
lemma consec (n : ℕ) :
    Int.fract (Real.sqrt 2 * n) < 3 / 4 ∨ Int.fract (Real.sqrt 2 * ((n + 1 : ℕ) : ℝ)) < 3 / 4 := by
  by_cases h : Int.fract (Real.sqrt 2 * n) < 3 / 4
  · exact Or.inl h
  · right
    push_neg at h
    obtain ⟨h1, h2⟩ := sqrt2_bounds
    have hf1 := Int.fract_lt_one (Real.sqrt 2 * n)
    have hdecomp := Int.floor_add_fract (Real.sqrt 2 * n)
    have hfl : ⌊Real.sqrt 2 * ((n + 1 : ℕ) : ℝ)⌋ = ⌊Real.sqrt 2 * n⌋ + 2 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> nlinarith
    rw [← Int.self_sub_floor, hfl]
    push_cast
    nlinarith

end OMA.P475589

open OMA.P475589 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475589.main) := by
  intro h
  classical
  set R : Set ℕ := {n | Int.fract (Real.sqrt 2 * n) < 3 / 4} with hR
  have hdens : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c * n ≤ ((R ∩ Set.Icc 1 n).ncard : ℝ) := by
    refine ⟨1 / 4, by norm_num, 2, fun n hn => ?_⟩
    let g : ℕ → ℕ := fun k => if 2 * k + 1 ∈ R then 2 * k + 1 else 2 * k + 2
    have hgmem : ∀ k ∈ (↑(Finset.range (n / 2)) : Set ℕ), g k ∈ R ∩ Set.Icc 1 n := by
      intro k hk
      have hk' : k < n / 2 := Finset.mem_range.mp hk
      by_cases h1 : 2 * k + 1 ∈ R
      · simp only [g, if_pos h1]
        exact ⟨h1, by omega, by omega⟩
      · simp only [g, if_neg h1]
        have h2 := consec (2 * k + 1)
        refine ⟨?_, by omega, by omega⟩
        rcases h2 with h2 | h2
        · exact absurd h2 h1
        · exact h2
    have hginj : Set.InjOn g (↑(Finset.range (n / 2)) : Set ℕ) := by
      intro a _ b _ hab
      simp only [g] at hab
      split_ifs at hab <;> omega
    have hcard := Set.ncard_le_ncard_of_injOn g hgmem hginj (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_range] at hcard
    have hcast : ((n / 2 : ℕ) : ℝ) ≤ ((R ∩ Set.Icc 1 n).ncard : ℝ) := by exact_mod_cast hcard
    have h4 : n ≤ 4 * (n / 2) := by omega
    have h4' : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h4
    linarith
  have hdense := h R hdens (Real.sqrt 2) irrational_sqrt_two
  let U : Set Circle := {w | 0 < (w : ℂ).re ∧ (w : ℂ).im < 0}
  have hUopen : IsOpen U := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
    · exact isOpen_lt (Complex.continuous_im.comp continuous_subtype_val) continuous_const
  have hUne : U.Nonempty := by
    refine ⟨Circle.exp (-(Real.pi / 4)), ?_, ?_⟩
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      rw [Real.cos_neg, Real.cos_pi_div_four]
      positivity
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      rw [Real.sin_neg, Real.sin_pi_div_four]
      have : 0 < Real.sqrt 2 / 2 := by positivity
      linarith
  obtain ⟨w, hwU, r, hr, rfl⟩ := hdense.inter_open_nonempty U hUopen hUne
  obtain ⟨hre, him⟩ := hwU
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hre
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at him
  have hfr : Int.fract (Real.sqrt 2 * r) < 3 / 4 := hr
  apply not_fourth (2 * Real.pi * Real.sqrt 2 * r) (Int.fract (Real.sqrt 2 * r))
    ⌊Real.sqrt 2 * r⌋ _ (Int.fract_nonneg _) hfr ⟨hre, him⟩
  have := Int.floor_add_fract (Real.sqrt 2 * r)
  have e : Real.sqrt 2 * r = ⌊Real.sqrt 2 * r⌋ + Int.fract (Real.sqrt 2 * r) := this.symm
  linear_combination (2 * Real.pi) * e
