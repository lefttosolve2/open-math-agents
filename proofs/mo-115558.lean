import OMAStatements.S_mo_115558
import Mathlib

-- Problem: MathOverflow 115558 (least convex piecewise-linear majorant of x / (c + y) on a strip).
-- Proof: with one affine piece, x / c is the pointwise least majorant. With k >= 2 pieces, the
-- majorants max(x / c - s y / c, s) force a least majorant to equal c / (c + y) on the ray x = c,
-- which is strictly convex there and so not a maximum of finitely many affine functions.

open OMA.S_mo_115558 in
theorem OMA.solution : type_of% @OMA.S_mo_115558.main := by
  intro c hc
  constructor
  · refine ⟨⟨fun _ => 1 / c, fun _ => 0, fun _ => 0, fun z =>
      ⟨fun i => le_of_eq (by ring), ⟨0, by ring⟩⟩⟩, ?_, ?_⟩
    · rintro z ⟨h0, h1, h2⟩
      exact div_le_div_of_nonneg_left h0 hc (by linarith)
    · rintro h ⟨a, b, d, hh⟩ hmaj z ⟨h0, h1, h2⟩
      have heq : ∀ z : ℝ × ℝ, h z = a 0 * z.1 + b 0 * z.2 + d 0 := by
        intro z
        obtain ⟨i, hi⟩ := (hh z).2
        rw [hi, Fin.eq_zero i]
      have hb : 0 ≤ b 0 := by
        by_contra hneg
        push_neg at hneg
        have hb0 : b 0 ≠ 0 := ne_of_lt hneg
        have hpos : 0 ≤ (|d 0| + 1) / (-(b 0)) :=
          div_nonneg (by positivity) (by linarith)
        have h3 := hmaj (0, (|d 0| + 1) / (-(b 0))) ⟨le_refl _, hc.le, hpos⟩
        rw [heq] at h3
        simp only [ratio, zero_div, mul_zero, zero_add] at h3
        have e : b 0 * ((|d 0| + 1) / -(b 0)) = -(|d 0| + 1) := by field_simp
        rw [e] at h3
        linarith [le_abs_self (d 0)]
      have hx := hmaj (z.1, 0) ⟨h0, h1, le_refl _⟩
      rw [heq] at hx
      simp only [ratio, add_zero, mul_zero] at hx
      rw [heq]
      show z.1 / c ≤ _
      nlinarith [mul_nonneg hb h2]
  · rintro k hk ⟨g, ⟨a, b, d, hg⟩, hmaj, hleast⟩
    -- Step A: g agrees with the ratio on the ray x = c
    have hA : ∀ y : ℝ, 0 ≤ y → g (c, y) = c / (c + y) := by
      intro y hy
      have hcy : 0 < c + y := by linarith
      apply le_antisymm
      · have hsdef : (c / (c + y)) * (c + y) = c := by field_simp
        generalize c / (c + y) = s at hsdef ⊢
        have hM : MaxOfAffine k (fun z : ℝ × ℝ => max (z.1 / c - s * z.2 / c) s) := by
          refine ⟨fun i => if i.val = 0 then 1 / c else 0,
            fun i => if i.val = 0 then -s / c else 0,
            fun i => if i.val = 0 then 0 else s, fun z => ⟨fun i => ?_, ?_⟩⟩
          · by_cases hi : i.val = 0
            · simp only [hi, if_true]
              exact le_trans (le_of_eq (by ring)) (le_max_left _ _)
            · simp only [hi, if_false]
              exact le_trans (le_of_eq (by ring)) (le_max_right _ _)
          · by_cases hcase : s ≤ z.1 / c - s * z.2 / c
            · refine ⟨⟨0, by omega⟩, ?_⟩
              simp only [if_true]
              rw [max_eq_left hcase]; ring
            · push_neg at hcase
              refine ⟨⟨1, by omega⟩, ?_⟩
              simp only [one_ne_zero, if_false]
              rw [max_eq_right hcase.le]; ring
        have hMaj : ∀ z, InDomain c z → ratio c z ≤ max (z.1 / c - s * z.2 / c) s := by
          rintro ⟨x, y'⟩ ⟨h0, h1, h2⟩
          simp only [ratio]
          simp only at h0 h1 h2
          have hcy' : 0 < c + y' := by linarith
          by_cases hs : x / (c + y') ≤ s
          · exact le_trans hs (le_max_right _ _)
          · push_neg at hs
            have hs' : s * (c + y') < x := by
              rw [lt_div_iff₀ hcy'] at hs; exact hs
            refine le_trans ?_ (le_max_left _ _)
            rw [div_le_iff₀ hcy']
            have e : (x / c - s * y' / c) * (c + y') = x + y' * (x - s * (c + y')) / c := by
              field_simp; ring
            rw [e]
            have : 0 ≤ y' * (x - s * (c + y')) / c :=
              div_nonneg (mul_nonneg h2 (by linarith)) hc.le
            linarith
        have h4 := hleast _ hM hMaj (c, y) ⟨hc.le, le_refl _, hy⟩
        refine le_trans h4 (le_of_eq ?_)
        simp only
        have e : c / c - s * y / c = s := by
          field_simp
          linarith
        rw [e, max_self]
      · exact hmaj (c, y) ⟨hc.le, le_refl _, hy⟩
    -- Step B: pigeonhole on k+1 points
    have hex : ∀ j : Fin (k + 1), ∃ i : Fin k,
        c / (c + (j.val : ℝ) * c) = a i * c + b i * ((j.val : ℝ) * c) + d i := by
      intro j
      have hy : (0:ℝ) ≤ (j.val : ℝ) * c := by positivity
      obtain ⟨i, hi⟩ := (hg (c, (j.val : ℝ) * c)).2
      exact ⟨i, by rw [← hA _ hy]; exact hi⟩
    choose idx hidx using hex
    obtain ⟨j1, j2, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by simp)
    have h1 := hidx j1
    have h2 := hidx j2
    rw [hij] at h1
    set i := idx j2
    have hne' : (j1.val : ℝ) ≠ (j2.val : ℝ) := by
      intro h; apply hne; exact Fin.ext (by exact_mod_cast h)
    have hu : (0:ℝ) ≤ (j1.val : ℝ) := by positivity
    have hv : (0:ℝ) ≤ (j2.val : ℝ) := by positivity
    generalize (j1.val : ℝ) = u at *
    generalize (j2.val : ℝ) = v at *
    have hmid : (0:ℝ) ≤ (u + v) / 2 * c := by positivity
    have h3 := (hg (c, (u + v) / 2 * c)).1 i
    rw [hA _ hmid] at h3
    simp only at h3
    have e1 : c / (c + u * c) = 1 / (1 + u) := by field_simp
    have e2 : c / (c + v * c) = 1 / (1 + v) := by field_simp
    have e3 : c / (c + (u + v) / 2 * c) = 2 / (2 + u + v) := by field_simp; ring
    rw [e1] at h1
    rw [e2] at h2
    rw [e3] at h3
    have h5 : (1 / (1 + u) + 1 / (1 + v)) / 2 ≤ 2 / (2 + u + v) := by
      rw [h1, h2]; linarith
    have hu1 : 0 < 1 + u := by linarith
    have hv1 : 0 < 1 + v := by linarith
    rw [div_add_div _ _ hu1.ne' hv1.ne', div_div, div_le_div_iff₀ (by positivity) (by positivity)] at h5
    have h6 : 0 < (u - v) ^ 2 := by
      have : u - v ≠ 0 := sub_ne_zero.mpr hne'
      positivity
    nlinarith
