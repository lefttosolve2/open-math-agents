import OMAStatements.S_mo_252461
import Mathlib

/-!
# Proof of OMA.S_mo_252461.main

Proves all four properties of `OMA.S_mo_252461.squarePower` on `S = [0, 1]^2`:
1. Continuity on `S`: restricting via the non-negative clamp `(max p.1 0, max p.2 0)` eliminates
   the third-quadrant discontinuity along `y = x < 0`, yielding a globally continuous piecewise-linear
   function that agrees with `squarePower` on `S`.
2. Surjectivity and range equality `squarePower '' S = [-1, 1]^2`: proved by checking `[ -1, 1 ]^2`
   containment on each of the four linear sectors and explicitly inverting the four triangles
   `|v| ≤ u`, `|u| ≤ v`, `|v| ≤ -u`, and `|u| ≤ -v` into `S`.
3. Origin fixpoint `squarePower (0, 0) = (0, 0)`.
4. Boundary gluing `squarePower (t, 0) = squarePower (0, t)` for all `t ∈ [0, 1]`.
-/

open Set OMA.S_mo_252461

theorem OMA.solution : type_of% @OMA.S_mo_252461.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · let clamp : ℝ × ℝ → ℝ × ℝ := fun p => (max p.1 0, max p.2 0)
    let f1 : ℝ × ℝ → ℝ × ℝ := fun p =>
      if 2 * p.2 ≤ p.1 then (p.1, 4 * p.2 - p.1) else (3 * p.1 - 4 * p.2, p.1)
    let f2 : ℝ × ℝ → ℝ × ℝ := fun p =>
      if p.2 ≤ 2 * p.1 then (-p.2, 4 * p.1 - 3 * p.2) else (p.2 - 4 * p.1, -p.2)
    let g : ℝ × ℝ → ℝ × ℝ := fun p =>
      if (clamp p).2 ≤ (clamp p).1 then f1 (clamp p) else f2 (clamp p)
    have hclamp : Continuous clamp :=
      (continuous_fst.max continuous_const).prodMk (continuous_snd.max continuous_const)
    have hf1 : Continuous f1 := by
      refine Continuous.if_le ?_ ?_ ?_ ?_ ?_
      · exact continuous_fst.prodMk ((continuous_const.mul continuous_snd).sub continuous_fst)
      · exact ((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)).prodMk
          continuous_fst
      · exact continuous_const.mul continuous_snd
      · exact continuous_fst
      · intro p hp
        ext <;> dsimp <;> linarith
    have hf2 : Continuous f2 := by
      refine Continuous.if_le ?_ ?_ ?_ ?_ ?_
      · exact continuous_snd.neg.prodMk
          ((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd))
      · exact (continuous_snd.sub (continuous_const.mul continuous_fst)).prodMk continuous_snd.neg
      · exact continuous_snd
      · exact continuous_const.mul continuous_fst
      · intro p hp
        ext <;> dsimp <;> linarith
    have hg : Continuous g := by
      refine Continuous.if_le (hf1.comp hclamp) (hf2.comp hclamp)
        (continuous_snd.comp hclamp) (continuous_fst.comp hclamp) ?_
      intro p hp
      dsimp only [Function.comp_apply, clamp, f1, f2] at hp ⊢
      have hx : 0 ≤ max p.1 0 := le_max_right _ _
      by_cases h0 : max p.1 0 = 0
      · have hy0 : max p.2 0 = 0 := hp.trans h0
        simp [h0, hy0]
      · have hpos : 0 < max p.1 0 := lt_of_le_of_ne hx (Ne.symm h0)
        rw [if_neg (by linarith), if_pos (by linarith)]
        ext <;> dsimp <;> linarith
    refine hg.continuousOn.congr ?_
    rintro ⟨x, y⟩ ⟨⟨hx0, _⟩, ⟨hy0, _⟩⟩
    dsimp only at hx0 hy0
    simp only [g, clamp, f1, f2, squarePower, max_eq_left hx0, max_eq_left hy0]
  · ext ⟨u, v⟩
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hxy⟩
      rw [← hxy]
      dsimp only [squarePower]
      split_ifs <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
    · rintro ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
      by_cases h1 : |v| ≤ u
      · obtain ⟨hvu1, hvu2⟩ := abs_le.mp h1
        refine ⟨(u, (u + v) / 4), ⟨⟨by linarith, hu1⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
        dsimp only [squarePower]
        rw [if_pos (by linarith), if_pos (by linarith)]
        refine Prod.ext (by ring) (by ring)
      · by_cases h2 : |u| ≤ v
        · obtain ⟨huv1, huv2⟩ := abs_le.mp h2
          have huvlt : u < v := by
            by_contra hle
            push Not at hle
            exact h1 (abs_le.mpr ⟨by linarith, by linarith⟩)
          refine ⟨(v, (3 * v - u) / 4), ⟨⟨by linarith, hv1⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
          dsimp only [squarePower]
          rw [if_pos (by linarith), if_neg (by linarith)]
          refine Prod.ext (by ring) (by ring)
        · by_cases h3 : |v| ≤ -u
          · obtain ⟨hvu1, hvu2⟩ := abs_le.mp h3
            have hvlt : v < -u := by
              by_contra hle
              push Not at hle
              exact h2 (abs_le.mpr ⟨by linarith, by linarith⟩)
            refine ⟨((-3 * u + v) / 4, -u), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
            dsimp only [squarePower]
            rw [if_neg (by linarith), if_pos (by linarith)]
            refine Prod.ext (by ring) (by ring)
          · rw [not_le] at h1 h2 h3
            have h_abs : |u| < |v| := abs_lt.mpr ⟨by linarith, h1⟩
            have hv_neg : v < 0 := by
              by_contra hv_nonneg
              push Not at hv_nonneg
              rw [abs_of_nonneg hv_nonneg] at h_abs
              linarith
            have h4 : |u| < -v := by rwa [abs_of_neg hv_neg] at h_abs
            obtain ⟨huv1, huv2⟩ := abs_lt.mp h4
            refine ⟨((-v - u) / 4, -v), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
            dsimp only [squarePower]
            rw [if_neg (by linarith), if_neg (by linarith)]
            refine Prod.ext (by ring) (by ring)
  · norm_num [squarePower]
  · intro t ⟨ht0, ht1⟩
    dsimp only [squarePower]
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · norm_num
    · rw [if_pos ht0, if_pos (by linarith), if_neg (by linarith), if_neg (by linarith)]
      refine Prod.ext (by ring) (by ring)
