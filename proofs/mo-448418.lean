import OMAStatements.S_mo_448418

open Set Finset
open scoped BigOperators

namespace OMA.P_mo_448418

open OMA.S_mo_448418

private lemma abs_sub_le_variation {f : ℝ → ℝ} (hf : Continuous f) {x δ y : ℝ}
    (hy : y ∈ Icc x (x + δ)) :
    |f x - f y| ≤ variation f x δ := by
  have hbdd : BddAbove ((fun z => |f x - f z|) '' Icc x (x + δ)) := by
    have hcont : Continuous (fun z : ℝ => |f x - f z|) :=
      continuous_abs.comp (continuous_const.sub hf)
    exact (isCompact_Icc.image hcont).bddAbove
  exact le_csSup hbdd ⟨y, hy, rfl⟩

private lemma abs_sub_zero_le_sum_variation {f : ℝ → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    ∀ (i : ℕ) (x : ℝ), x ∈ Icc ((i : ℝ) * δ) (((i + 1 : ℕ) : ℝ) * δ) →
      |f x - f 0| ≤ ∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ := by
  intro i
  induction i with
  | zero =>
    intro x hx
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul] at hx
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul]
    rw [abs_sub_comm]
    exact abs_sub_le_variation hf (by simpa only [zero_add] using hx)
  | succ i ih =>
    intro x hx
    have hprev_mem : ((i + 1 : ℕ) : ℝ) * δ ∈ Icc ((i : ℝ) * δ) (((i + 1 : ℕ) : ℝ) * δ) := by
      refine ⟨?_, le_rfl⟩
      push_cast
      linarith
    have h1 : |f (((i + 1 : ℕ) : ℝ) * δ) - f 0| ≤
        ∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ :=
      ih (((i + 1 : ℕ) : ℝ) * δ) hprev_mem
    have hx' : x ∈ Icc (((i + 1 : ℕ) : ℝ) * δ) (((i + 1 : ℕ) : ℝ) * δ + δ) := by
      refine ⟨hx.1, ?_⟩
      have hcast : (((i + 1 + 1 : ℕ) : ℝ) * δ) = ((i + 1 : ℕ) : ℝ) * δ + δ := by
        push_cast; ring
      linarith [hx.2]
    have h2 : |f (((i + 1 : ℕ) : ℝ) * δ) - f x| ≤ variation f (((i + 1 : ℕ) : ℝ) * δ) δ :=
      abs_sub_le_variation hf hx'
    rw [Finset.sum_range_succ]
    have htri : |f x - f 0| ≤ |f (((i + 1 : ℕ) : ℝ) * δ) - f x| + |f (((i + 1 : ℕ) : ℝ) * δ) - f 0| := by
      have heq : f x - f 0 = -(f (((i + 1 : ℕ) : ℝ) * δ) - f x) + (f (((i + 1 : ℕ) : ℝ) * δ) - f 0) := by
        ring
      rw [heq]
      calc
        |-(f (((i + 1 : ℕ) : ℝ) * δ) - f x) + (f (((i + 1 : ℕ) : ℝ) * δ) - f 0)|
            ≤ |-(f (((i + 1 : ℕ) : ℝ) * δ) - f x)| + |f (((i + 1 : ℕ) : ℝ) * δ) - f 0| :=
              abs_add_le _ _
        _ = |f (((i + 1 : ℕ) : ℝ) * δ) - f x| + |f (((i + 1 : ℕ) : ℝ) * δ) - f 0| := by
              rw [abs_neg]
    linarith

theorem solution :
    ∀ (f : ℝ → ℝ), Continuous f →
    ∀ (a c δ : ℝ) (k n : ℕ),
      0 < δ → (k : ℝ) * δ ≤ c → c ≤ a → k ≤ n → c ≤ (n : ℝ) * δ →
      let M := sSup ((fun x => |f x|) '' Icc 0 a)
      let u (i : ℕ) := min c ((i : ℝ) * δ)
      |∫ x in (k : ℝ) * δ..c, f x - f 0| ≤
        ∑ i ∈ Finset.Ico k n, (u (i + 1) - u i) *
          min (M + |f 0|) (∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ) := by
  intro f hf a c δ k n hδ hkc hca hkn hcn
  let M : ℝ := sSup ((fun x => |f x|) '' Icc 0 a)
  let u : ℕ → ℝ := fun i => min c ((i : ℝ) * δ)
  have hu_k : u k = (k : ℝ) * δ := min_eq_right hkc
  have hu_n : u n = c := min_eq_left hcn
  have hu_mono : ∀ i : ℕ, u i ≤ u (i + 1) := by
    intro i
    apply min_le_min le_rfl
    push_cast
    linarith
  have hsplit : ∫ x in (k : ℝ) * δ..c, (f x - f 0) =
      ∑ i ∈ Finset.Ico k n, ∫ x in u i..u (i + 1), (f x - f 0) := by
    rw [← hu_k, ← hu_n]
    exact (intervalIntegral.sum_integral_adjacent_intervals_Ico hkn fun i _ =>
      (hf.sub continuous_const).intervalIntegrable _ _).symm
  have hbddM : BddAbove ((fun x => |f x|) '' Icc 0 a) :=
    (isCompact_Icc.image (continuous_abs.comp hf)).bddAbove
  have hcell : ∀ i ∈ Finset.Ico k n,
      |∫ x in u i..u (i + 1), (f x - f 0)| ≤
        (u (i + 1) - u i) *
          min (M + |f 0|) (∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ) := by
    intro i hi
    have hik : k ≤ i := (Finset.mem_Ico.mp hi).1
    have hle : u i ≤ u (i + 1) := hu_mono i
    by_cases hceq : u i = u (i + 1)
    · rw [hceq, intervalIntegral.integral_same, abs_zero, sub_self, zero_mul]
    · have hlt : u i < u (i + 1) := lt_of_le_of_ne hle hceq
      have hui_lt_c : u i < c := lt_of_lt_of_le hlt (min_le_left _ _)
      have hui_eq : u i = (i : ℝ) * δ := by
        dsimp only [u] at hui_lt_c ⊢
        rcases le_total c ((i : ℝ) * δ) with h | h
        · rw [min_eq_left h] at hui_lt_c
          exact (lt_irrefl c hui_lt_c).elim
        · exact min_eq_right h
      have hbound_pt : ∀ x ∈ Icc (u i) (u (i + 1)),
          |f x - f 0| ≤
            min (M + |f 0|) (∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ) := by
        intro x hx
        refine le_min ?_ ?_
        · have hx0a : x ∈ Icc 0 a := by
            refine ⟨?_, ?_⟩
            · have hk0 : (0 : ℝ) ≤ (k : ℝ) * δ := by positivity
              have hki : (k : ℝ) * δ ≤ (i : ℝ) * δ := by
                have hcast : (k : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hik
                exact mul_le_mul_of_nonneg_right hcast hδ.le
              linarith [hx.1, hui_eq]
            · exact hx.2.trans ((min_le_left _ _).trans hca)
          have hfxM : |f x| ≤ M := le_csSup hbddM ⟨x, hx0a, rfl⟩
          calc
            |f x - f 0| ≤ |f x| + |f 0| := abs_sub _ _
            _ ≤ M + |f 0| := by linarith
        · have hxcell : x ∈ Icc ((i : ℝ) * δ) (((i + 1 : ℕ) : ℝ) * δ) :=
            ⟨by linarith [hx.1, hui_eq], hx.2.trans (min_le_right _ _)⟩
          exact abs_sub_zero_le_sum_variation hf hδ i x hxcell
      calc
        |∫ x in u i..u (i + 1), (f x - f 0)|
            ≤ ∫ x in u i..u (i + 1), |f x - f 0| :=
              intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ _ in u i..u (i + 1),
              min (M + |f 0|) (∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ) := by
              refine intervalIntegral.integral_mono_on hle
                ((continuous_abs.comp (hf.sub continuous_const)).intervalIntegrable _ _)
                intervalIntegrable_const hbound_pt
        _ = (u (i + 1) - u i) *
              min (M + |f 0|) (∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hsplit]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)

end OMA.P_mo_448418

theorem OMA.solution : type_of% @OMA.S_mo_448418.main := OMA.P_mo_448418.solution
