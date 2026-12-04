import OMAStatements.S_mo_448418
import Mathlib

open Set
open scoped BigOperators

namespace OMA.X448418

open OMA.S_mo_448418

theorem var_ge (f : ℝ → ℝ) (hf : Continuous f) (x δ y : ℝ) (hy : y ∈ Icc x (x + δ)) :
    |f x - f y| ≤ variation f x δ := by
  unfold variation
  apply le_csSup _ (mem_image_of_mem _ hy)
  exact (isCompact_Icc.image (by fun_prop : Continuous fun y => |f x - f y|)).bddAbove

theorem tele (f : ℝ → ℝ) (hf : Continuous f) (δ : ℝ) (hδ : 0 < δ) :
    ∀ i : ℕ, ∀ x ∈ Icc ((i : ℝ) * δ) ((i : ℝ) * δ + δ),
      |f x - f 0| ≤ ∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ := by
  intro i
  induction i with
  | zero =>
    intro x hx
    simp only [Nat.cast_zero, zero_mul, zero_add, Finset.range_one, Finset.sum_singleton] at hx ⊢
    rw [abs_sub_comm]
    exact var_ge f hf 0 δ x (by simpa using hx)
  | succ i ih =>
    intro x hx
    rw [Finset.sum_range_succ]
    have h1 := var_ge f hf (((i + 1 : ℕ) : ℝ) * δ) δ x hx
    have h2 := ih (((i + 1 : ℕ) : ℝ) * δ) ⟨by push_cast; nlinarith, by push_cast; linarith⟩
    calc |f x - f 0| ≤ |f (((i + 1 : ℕ) : ℝ) * δ) - f x| + |f (((i + 1 : ℕ) : ℝ) * δ) - f 0| := by
          rw [abs_sub_comm (f _) (f x)]
          exact abs_sub_le _ _ _
      _ ≤ _ := by linarith

end OMA.X448418

open Set OMA.S_mo_448418 OMA.X448418 in
theorem OMA.solution : type_of% @OMA.S_mo_448418.main := by
  intro f hf a c δ k n hδ hkc hca hkn hcn M u
  have hu_mono : Monotone u := by
    intro i j hij
    apply min_le_min_left
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    nlinarith
  have huk : u k = (k : ℝ) * δ := min_eq_right hkc
  have hun : u n = c := min_eq_left hcn
  have hg : Continuous fun x => f x - f 0 := by fun_prop
  -- split the integral
  have hsplit : (∫ x in (k : ℝ) * δ..c, f x - f 0) =
      ∑ i ∈ Finset.Ico k n, ∫ x in u i..u (i + 1), f x - f 0 := by
    rw [Finset.sum_Ico_eq_sum_range]
    have := intervalIntegral.sum_integral_adjacent_intervals (f := fun x => f x - f 0)
      (a := fun j => u (k + j)) (n := n - k) (μ := MeasureTheory.volume)
      (fun j _ => hg.intervalIntegrable _ _)
    simp only [add_zero, Nat.add_sub_cancel' hkn] at this
    rw [huk, hun] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Nat.add_assoc]
  have hbdd : BddAbove ((fun x => |f x|) '' Icc 0 a) :=
    (isCompact_Icc.image (by fun_prop : Continuous fun x => |f x|)).bddAbove
  rw [hsplit]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i hi => ?_))
  rw [Finset.mem_Ico] at hi
  have hle : u i ≤ u (i + 1) := hu_mono (Nat.le_succ i)
  rw [mul_comm, ← abs_of_nonneg (sub_nonneg.2 hle)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := u i) (b := u (i + 1))
    (f := fun x => f x - f 0)
    (C := min (M + |f 0|) (∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ)) ?_
  · simpa only [Real.norm_eq_abs] using this
  intro x hx
  rw [uIoc_of_le hle] at hx
  obtain ⟨hx1, hx2⟩ := hx
  have hi0 : (0 : ℝ) ≤ (i : ℝ) * δ := by positivity
  have hki : (k : ℝ) * δ ≤ (i : ℝ) * δ := by
    have : (k : ℝ) ≤ i := by exact_mod_cast hi.1
    nlinarith
  -- u i = i δ (otherwise the interval is empty)
  have hui : u i = (i : ℝ) * δ := by
    by_contra hne
    have hc : u i = c := by
      rcases min_choice c ((i : ℝ) * δ) with h | h
      · exact h
      · exact absurd h hne
    have : u (i + 1) ≤ c := min_le_left _ _
    linarith
  rw [hui] at hx1
  have hxc : x ≤ c := hx2.trans (min_le_left _ _)
  have hxi : x ≤ (i : ℝ) * δ + δ := by
    have := hx2.trans (min_le_right c (((i + 1 : ℕ) : ℝ) * δ))
    push_cast at this; linarith
  rw [Real.norm_eq_abs]
  apply le_min
  · have hM : |f x| ≤ M := le_csSup hbdd (mem_image_of_mem _ ⟨by linarith, by linarith⟩)
    calc |f x - f 0| ≤ |f x| + |f 0| := abs_sub _ _
      _ ≤ M + |f 0| := by linarith
  · exact tele f hf δ hδ i x ⟨hx1.le, hxi⟩
