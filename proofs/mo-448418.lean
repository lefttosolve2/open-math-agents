import OMAStatements.S_mo_448418

open OMA.S_mo_448418

namespace OMA.P_mo_448418

open Set

theorem main' (f : ℝ → ℝ) (hf : Continuous f) (a c δ : ℝ) (k n : ℕ)
    (hδ : 0 < δ) (hkc : (k : ℝ) * δ ≤ c) (hca : c ≤ a) (hkn : k ≤ n) (hcn : c ≤ (n : ℝ) * δ) :
    |∫ x in (k : ℝ) * δ..c, f x - f 0| ≤
      ∑ i ∈ Finset.Ico k n, (min c (((i + 1 : ℕ) : ℝ) * δ) - min c ((i : ℝ) * δ)) *
        min (sSup ((fun x => |f x|) '' Icc 0 a) + |f 0|)
          (∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ) := by
  have hgc : Continuous fun x => f x - f 0 := hf.sub continuous_const
  have hmono : ∀ i : ℕ, min c ((i : ℝ) * δ) ≤ min c (((i + 1 : ℕ) : ℝ) * δ) := by
    intro i
    apply min_le_min le_rfl
    push_cast
    nlinarith
  have hvar : ∀ t y, y ∈ Icc t (t + δ) → |f t - f y| ≤ variation f t δ := by
    intro t y hy
    have hc : Continuous fun y => |f t - f y| := (continuous_const.sub hf).abs
    exact le_csSup (isCompact_Icc.image hc).bddAbove ⟨y, hy, rfl⟩
  have tele : ∀ i : ℕ, ∀ x ∈ Icc ((i : ℝ) * δ) (((i + 1 : ℕ) : ℝ) * δ),
      |f x - f 0| ≤ ∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ := by
    intro i
    induction i with
    | zero =>
      intro x hx
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, Finset.range_one,
        Finset.sum_singleton] at hx ⊢
      rw [abs_sub_comm]
      exact hvar 0 x ⟨hx.1, by simpa using hx.2⟩
    | succ i ih =>
      intro x hx
      rw [Finset.sum_range_succ]
      have h1 := ih (((i + 1 : ℕ) : ℝ) * δ) ⟨by push_cast; nlinarith, le_rfl⟩
      have h2 := hvar (((i + 1 : ℕ) : ℝ) * δ) x ⟨hx.1, by
        have := hx.2
        push_cast at this ⊢
        linarith⟩
      have h3 := abs_sub_le (f x) (f (((i + 1 : ℕ) : ℝ) * δ)) (f 0)
      rw [abs_sub_comm (f x) (f (((i + 1 : ℕ) : ℝ) * δ))] at h3
      linarith
  have hsum : ∑ i ∈ Finset.Ico k n,
      ∫ x in min c ((i : ℝ) * δ)..min c (((i + 1 : ℕ) : ℝ) * δ), (f x - f 0) =
      ∫ x in min c ((k : ℝ) * δ)..min c ((n : ℝ) * δ), (f x - f 0) :=
    intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun i : ℕ => min c ((i : ℝ) * δ))
      hkn (fun i _ => hgc.intervalIntegrable _ _)
  rw [min_eq_right hkc, min_eq_left hcn] at hsum
  rw [← hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have hbdd : BddAbove ((fun x => |f x|) '' Icc 0 a) := (isCompact_Icc.image hf.abs).bddAbove
  have hb : ∀ x ∈ Set.uIoc (min c ((i : ℝ) * δ)) (min c (((i + 1 : ℕ) : ℝ) * δ)),
      ‖f x - f 0‖ ≤ min (sSup ((fun x => |f x|) '' Icc 0 a) + |f 0|)
          (∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ) := by
    intro x hx
    rw [Set.uIoc_of_le (hmono i)] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hxc : x ≤ c := hx2.trans (min_le_left _ _)
    have hxi1 : x ≤ ((i + 1 : ℕ) : ℝ) * δ := hx2.trans (min_le_right _ _)
    have hxi : (i : ℝ) * δ < x := by
      rcases min_lt_iff.mp hx1 with h | h
      · exact absurd hxc (not_le.mpr h)
      · exact h
    have hx0 : 0 ≤ x := le_trans (by positivity) hxi.le
    rw [Real.norm_eq_abs]
    apply le_min
    · have h1 : |f x| ≤ sSup ((fun x => |f x|) '' Icc 0 a) :=
        le_csSup hbdd ⟨x, ⟨hx0, hxc.trans hca⟩, rfl⟩
      have h := abs_sub_le (f x) 0 (f 0)
      simp only [sub_zero, zero_sub, abs_neg] at h
      linarith
    · exact tele i x ⟨hxi.le, hxi1⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hmono i))] at h
  exact h.trans (le_of_eq (mul_comm _ _))

end OMA.P_mo_448418

theorem OMA.solution : type_of% @OMA.S_mo_448418.main := by
  intro f hf a c δ k n h1 h2 h3 h4 h5
  exact OMA.P_mo_448418.main' f hf a c δ k n h1 h2 h3 h4 h5
