import OMAStatements.S_arxiv_2311_17052
import Mathlib

open OMA.S_arxiv_2311_17052 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17052.main := by
  intro lam hlam
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hss : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  set s := Real.sqrt lam with hsdef
  have hL : ∀ ζ < 1, L (-ζ) = 1 / (1 - ζ) := by
    intro ζ hζ
    unfold L
    have he : (fun x : ℝ => Real.exp (-(-ζ) * x) * Real.exp (-x)) =
        fun x => Real.exp ((ζ - 1) * x) := by
      funext x; rw [← Real.exp_add]; ring_nf
    rw [he, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, neg_div, ← div_neg,
      neg_sub]
  have hv : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, v lam ζ = lam / (1 - ζ) + 1 / ζ := by
    rintro ζ ⟨h0, h1⟩
    unfold v
    rw [hL ζ h1]
    have : 1 - ζ ≠ 0 := by linarith
    have : ζ ≠ 0 := h0.ne'
    field_simp
    ring
  have hid : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
      v lam ζ - (1 + s) ^ 2 = (s * ζ - (1 - ζ)) ^ 2 / (ζ * (1 - ζ)) := by
    intro ζ hζ
    rw [hv ζ hζ, ← hss]
    have : 1 - ζ ≠ 0 := by linarith [hζ.2]
    have : ζ ≠ 0 := hζ.1.ne'
    field_simp
    ring
  have hQ : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, ∀ w : ℝ,
      ζ * (1 - ζ) * (v lam ζ - w) = w * ζ ^ 2 - (1 + w - lam) * ζ + 1 := by
    intro ζ hζ w
    rw [hv ζ hζ]
    have : 1 - ζ ≠ 0 := by linarith [hζ.2]
    have : ζ ≠ 0 := hζ.1.ne'
    field_simp
    ring
  set t := 1 + s with htdef
  have ht0 : 0 < t := by linarith
  have hz0 : 1 / t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one ht0).2 (by linarith)⟩
  have hvz0 : v lam (1 / t) = t ^ 2 := by
    have h := hid (1 / t) hz0
    have : s * (1 / t) - (1 - 1 / t) = 0 := by
      rw [htdef]; field_simp; ring
    have h' : v lam (1 / t) - t ^ 2 = 0 := by rw [h, this]; simp
    linarith
  refine ⟨fun ζ hζ => hv ζ hζ, ⟨⟨1 / t, hz0, hvz0⟩, ?_⟩, ?_, ?_⟩
  · rintro y ⟨ζ, hζ, rfl⟩
    have h := hid ζ hζ
    have : 0 ≤ (s * ζ - (1 - ζ)) ^ 2 / (ζ * (1 - ζ)) :=
      div_nonneg (sq_nonneg _) (mul_pos hζ.1 (by linarith [hζ.2])).le
    linarith
  · intro ζ hζ
    constructor
    · intro h
      have h2 := hid ζ hζ
      rw [h, sub_self] at h2
      have hpos : 0 < ζ * (1 - ζ) := mul_pos hζ.1 (by linarith [hζ.2])
      have h3 : (s * ζ - (1 - ζ)) ^ 2 = 0 := by
        rcases (div_eq_zero_iff.1 h2.symm) with h4 | h4
        · exact h4
        · exact absurd h4 hpos.ne'
      have h4 : s * ζ - (1 - ζ) = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h3
      rw [eq_div_iff ht0.ne', htdef]
      linarith
    · rintro rfl; exact hvz0
  · intro w hw
    have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
    have hr := Real.sq_sqrt hw0.le
    have hr0 := Real.sqrt_nonneg w
    set r := Real.sqrt w with hrdef
    have hrt : t ≤ r := Real.le_sqrt_of_sq_le hw
    set B := 1 + w - lam with hB
    have hBpos : 0 < B := by
      rw [hB, ← hss]; nlinarith
    have hD : 0 ≤ B ^ 2 - 4 * w := by
      have e : B ^ 2 - 4 * w = (r - 1 - s) * (r - 1 + s) * (r + 1 - s) * (r + 1 + s) := by
        rw [hB, ← hss, ← hr]; ring
      rw [e]
      have a1 : 0 ≤ r - 1 - s := by linarith
      have a2 : 0 ≤ r - 1 + s := by linarith
      have a3 : 0 ≤ r + 1 - s := by linarith
      have a4 : 0 ≤ r + 1 + s := by linarith
      positivity
    have hsD := Real.sq_sqrt hD
    have hsD0 := Real.sqrt_nonneg (B ^ 2 - 4 * w)
    set sD := Real.sqrt (B ^ 2 - 4 * w) with hsDdef
    have hsDB : sD < B := by
      by_contra h
      push Not at h
      nlinarith
    have hQt : w - B * t + t ^ 2 = s * (t ^ 2 - w) := by
      rw [hB, htdef, ← hss]; ring
    have hzi : zetaInv lam w = (B - sD) / (2 * w) := rfl
    have hle : (B - sD) / (2 * w) ≤ 1 / t := by
      rw [div_le_div_iff₀ (by positivity) ht0]
      have key : B * t - 2 * w ≤ sD * t := by
        by_contra h
        push Not at h
        have hst : 0 ≤ sD * t := by positivity
        have h2 := mul_self_lt_mul_self hst h
        have : s * (t ^ 2 - w) ≤ 0 := by
          have : t ^ 2 - w ≤ 0 := by linarith
          nlinarith
        nlinarith
      linarith
    refine ⟨⟨?_, by rw [hzi]; exact hle⟩, ?_⟩
    · rw [hzi]; apply div_pos (by linarith) (by positivity)
    · intro ζ hζ
      have hζ1 : ζ < 1 := lt_of_le_of_lt hζ.2 hz0.2
      have hζI : ζ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hζ.1, hζ1⟩
      have hpos : 0 < ζ * (1 - ζ) := mul_pos hζ.1 (by linarith)
      have hq := hQ ζ hζI w
      rw [hzi]
      constructor
      · intro h
        rw [h, sub_self, mul_zero] at hq
        have hsq : (2 * w * ζ - B) ^ 2 = sD ^ 2 := by
          have hq' : w * ζ ^ 2 - B * ζ + 1 = 0 := by rw [hB]; linarith
          rw [hsD]; linear_combination (4 * w) * hq'
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h1 | h1
        · -- the larger root: forces sD = 0
          have hzt : ζ * t ≤ 1 := by
            have := hζ.2
            rw [le_div_iff₀ ht0] at this
            exact this
          have k1 : sD * t ≤ 2 * w - B * t := by
            have a1 := mul_le_mul_of_nonneg_left hzt (le_of_lt (by positivity : (0 : ℝ) < 2 * w))
            have a2 : sD * t = 2 * w * (ζ * t) - B * t := by rw [← h1]; ring
            linarith
          have hst : 0 ≤ sD * t := by positivity
          have k2 := mul_le_mul k1 k1 hst (by linarith)
          have k3 : 0 ≤ w - B * t + t ^ 2 := by
            have e : (2 * w - B * t) * (2 * w - B * t) - sD * t * (sD * t) =
                4 * w * (w - B * t + t ^ 2) := by
              have : sD * t * (sD * t) = sD ^ 2 * t ^ 2 := by ring
              rw [this, hsD]; ring
            have : 0 ≤ 4 * w * (w - B * t + t ^ 2) := by linarith
            exact (mul_nonneg_iff_of_pos_left (by positivity)).1 this
          have k4 : w = t ^ 2 := by
            rw [hQt] at k3
            have : 0 ≤ t ^ 2 - w := (mul_nonneg_iff_of_pos_left hs0).1 k3
            linarith
          have k5 : sD = 0 := by
            have : sD ^ 2 = 0 := by
              rw [hsD, hB, k4, ← hss, htdef]; ring
            exact pow_eq_zero_iff two_ne_zero |>.1 this
          rw [eq_div_iff (by positivity)]
          rw [k5] at h1 ⊢
          linarith
        · rw [eq_div_iff (by positivity)]
          linarith
      · intro h
        have hz : ζ * (2 * w) = B - sD := by
          rw [h]; field_simp
        have hq0 : w * ζ ^ 2 - (1 + w - lam) * ζ + 1 = 0 := by
          rw [← hB]
          have e : 4 * w * (w * ζ ^ 2 - B * ζ + 1) = (ζ * (2 * w) - B) ^ 2 - (B ^ 2 - 4 * w) := by
            ring
          rw [hz, ← hsD] at e
          have : 4 * w * (w * ζ ^ 2 - B * ζ + 1) = 0 := by rw [e]; ring
          rcases mul_eq_zero.1 this with h1 | h1
          · exact absurd h1 (by positivity)
          · exact h1
        rw [← hq] at hq0
        rcases mul_eq_zero.1 hq0 with h1 | h1
        · exact absurd h1 hpos.ne'
        · linarith
